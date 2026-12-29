/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.IID
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Moments.Basic

/-! # Concentration for visits on an arbitrary common scale
Castillo (2017), Theorem 1, p. 2078 and the count estimates
on pp. 2083–2085. The scale can include a regularization term
as well as the expected count of a larger event.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {n : ℕ} {E : Set X}

def eventCount (E : Set X) (y : Fin n → X) : ℝ := ∑ i, E.indicator (1 : X → ℝ) (y i)

theorem mgf_eventCount_eq (P : Measure X) [IsProbabilityMeasure P] (hE : MeasurableSet E)
    (n : ℕ) (s : ℝ) :
    mgf (eventCount E) (sampleLaw P n) s = (1+(exp s-1)*P.real E)^n := by
  let f := fun x => exp (s*E.indicator (1 : X → ℝ) x)
  have he : f = fun x => 1+(exp s-1)*E.indicator (1 : X → ℝ) x := by
    funext x
    by_cases h : x ∈ E <;> simp [f,h]
  have hi : Integrable (E.indicator (1 : X → ℝ)) P := (integrable_const _).indicator hE
  have hh : (∫ x, f x ∂P) = 1+(exp s-1)*P.real E := by
    rw [he,integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul,integral_indicator_one hE]
  unfold mgf eventCount sampleLaw
  simp_rw [Finset.mul_sum,exp_sum]
  change (∫ y, ∏ i, f (y i) ∂Measure.pi (fun _ : Fin n => P)) = _
  rw [integral_fintype_prod_eq_pow,Fintype.card_fin,hh]

theorem event_exp_integrable (P : Measure X) [IsProbabilityMeasure P]
    (hE : MeasurableSet E) (n : ℕ) (s : ℝ) :
    Integrable (fun x => exp (s*eventCount E x)) (sampleLaw P n) := by
  by_contra hh
  have he := mgf_undef (X := eventCount E) (μ := sampleLaw P n) (t := s) hh
  rw [mgf_eventCount_eq P hE] at he
  have hp : P.real E ≤ 1 := measureReal_le_one
  have hn : 0 ≤ P.real E := measureReal_nonneg
  have ht : 0 < 1+(exp s-1)*P.real E := by
    rcases hn.eq_or_lt with h|h
    · rw [← h];norm_num
    linarith [mul_pos (exp_pos s) h]
  exact (pow_pos ht n).ne' he

theorem event_chernoff_le (hE : MeasurableSet E) {A s : ℝ} (ha : n*P.real E ≤ A)
    (hs : |s| ≤ 1) :
    exp (-s*(n*P.real E+4*A*s))*mgf (eventCount E) (sampleLaw P n) s ≤ exp (-2*A*s^2) := by
  have he : exp s-1 ≤ s+2*s^2 := by
    have ht := (abs_le.mp (exp_bound hs (by norm_num : 0 < 2))).2
    norm_num [Finset.sum_range_succ,Nat.factorial,sq_abs] at ht
    nlinarith [sq_nonneg s]
  have hn : 0 ≤ P.real E := measureReal_nonneg
  have hp : 0 ≤ 1+(exp s-1)*P.real E := by
    linarith [(show P.real E ≤ 1 from measureReal_le_one),mul_nonneg (exp_pos s).le hn]
  rw [mgf_eventCount_eq P hE]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp
    (show 1+(exp s-1)*P.real E ≤ exp ((exp s-1)*P.real E) by
      rw [add_comm];exact add_one_le_exp _) n) (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right he (mul_nonneg (Nat.cast_nonneg n) hn),
    mul_le_mul_of_nonneg_right ha (sq_nonneg s)]

theorem event_count_deviation_le (hE : MeasurableSet E) {A t : ℝ}
    (ha : n*P.real E ≤ A) (ht : 0 < t) (hu : t ≤ 1) :
    (sampleLaw P n).real {x | A*t ≤ |eventCount E x-n*P.real E|} ≤ 2*exp (-(A*t^2)/8) := by
  let s := t/4
  have hs : 0 < s := by unfold s;positivity
  have hs₁ : |s| ≤ 1 := by rw [abs_of_pos hs];unfold s;linarith
  have h₁ := (measure_ge_le_exp_mul_mgf (X := eventCount E) (n*P.real E+4*A*s)
    hs.le (event_exp_integrable P hE n s)).trans (event_chernoff_le hE ha hs₁)
  have h₂ := (measure_le_le_exp_mul_mgf (X := eventCount E) (n*P.real E+4*A*(-s))
    (neg_nonpos.mpr hs.le) (event_exp_integrable P hE n (-s))).trans
      (event_chernoff_le hE ha (by rwa [abs_neg]))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq ?_))
  · intro y hy
    change n*P.real E+4*A*s ≤ eventCount E y ∨ eventCount E y ≤ n*P.real E+4*A*(-s)
    change A*t ≤ |eventCount E y-n*P.real E| at hy
    unfold s
    rcases le_total 0 (eventCount E y-n*P.real E) with h|h
    · rw [abs_of_nonneg h] at hy
      left;linarith
    rw [abs_of_nonpos h] at hy
    right;linarith
  rw [neg_sq,← two_mul,show -2*A*s^2 = -(A*t^2)/8 by unfold s;ring]

end NonparametricBayes
