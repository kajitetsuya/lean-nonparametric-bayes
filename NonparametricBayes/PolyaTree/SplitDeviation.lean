/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.DirichletDeviation
public import NonparametricBayes.PolyaTree.EventDeviation

/-! # Posterior split variation around the deterministic shrinkage center
Castillo (2017), Theorem 1, p. 2078 and the split comparisons
on pp. 2083–2085. Work with arbitrary nested events, and
allow unequal pseudocounts and small expected visit counts.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem averaged_event_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (K : Kernel X Y) [IsMarkovKernel K]
    {E : Set Y} (he : MeasurableSet E) {B : Set X} (hb : MeasurableSet B)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∉ B, (K x).real E ≤ a) :
    (K ∘ₘ P).real E ≤ P.real B+a := by
  have hm : Measurable (fun x => (K x).real E) := (K.measurable_coe he).ennreal_toReal
  have hh : (K ∘ₘ P).real E = ∫ x, (K x).real E ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => measureReal_nonneg)
      hm.aestronglyMeasurable,measureReal_def,Measure.bind_apply he K.aemeasurable]
    simp only [ofReal_measureReal (measure_ne_top _ _)]
  rw [hh]
  have hi := (integrable_const (μ := P) (1:ℝ)).indicator hb
  have hj := integrable_const (μ := P) a
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg) (hi.add hj)
    (ae_of_all _ fun x => ?_)).trans_eq ?_
  · rw [Pi.add_apply]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact measureReal_le_one.trans (le_add_of_nonneg_right ha)
    rw [indicator_of_notMem hx,zero_add]
    exact h x hx
  rw [integral_add' hi hj,integral_const,probReal_univ,one_smul]
  exact congrArg (· + a) (integral_indicator_one hb)

theorem split_ratio_tail_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {n : ℕ} {S E : Set X}
    (hs : MeasurableSet S) (he : MeasurableSet E) (hsub : E ⊆ S)
    (K : Kernel (Fin n → X) Y) [IsMarkovKernel K] {f : Y → ℝ} (hf : Measurable f)
    {a b A t : ℝ} (hA : A = b+n*P.real S) (hb : 0 < b) (ha : a ∈ Icc (0:ℝ) b)
    (ht : 0 < t) (hu : t ≤ 1)
    (hk : ∀ y, (K y).real {z | t < |f z-(a+eventCount E y)/(b+eventCount S y)|} ≤
      4*exp (-((b+eventCount S y)*t^2)/128)) :
    (K ∘ₘ sampleLaw P n).real {z | 2*t < |f z-(a+n*P.real E)/A|} ≤
      8*exp (-(A*t^2)/256) := by
  let B := fun U : Set X => {y : Fin n → X | A*(t/4) ≤ |eventCount U y-n*P.real U|}
  have hm (U : Set X) (hU : MeasurableSet U) : MeasurableSet (B U) := by
    have h : Measurable (eventCount U (n := n)) :=
      Finset.measurable_sum _ fun i _ =>
        (measurable_const.indicator hU).comp (measurable_pi_apply i)
    exact measurableSet_le measurable_const (by fun_prop)
  have h₀ : 0 ≤ n*P.real S := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have h₁ : n*P.real E ≤ n*P.real S := mul_le_mul_of_nonneg_left
    (measureReal_mono hsub) (Nat.cast_nonneg _)
  have hA' : 0 < A := by linarith
  have hc : a+n*P.real E ∈ Icc (0:ℝ) A := by
    exact ⟨add_nonneg ha.1 (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg),by linarith [ha.2]⟩
  have hh (U : Set X) (hU : MeasurableSet U) (h₃ : n*P.real U ≤ A) :
      (sampleLaw P n).real (B U) ≤ 2*exp (-(A*t^2)/256) := by
    refine (event_count_deviation_le hU h₃ (by positivity : 0 < t/4) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith [mul_nonneg hA'.le (sq_nonneg t)])) zero_le_two
  refine (averaged_event_le (sampleLaw P n) K
    (measurableSet_lt measurable_const (by fun_prop))
    ((hm E he).union (hm S hs)) (by positivity : 0 ≤ 4*exp (-(A*t^2)/256)) ?_).trans ?_
  · intro y hy
    have hx : |eventCount E y-n*P.real E| < A*(t/4) := lt_of_not_ge fun h => hy (Or.inl h)
    have hz : |eventCount S y-n*P.real S| < A*(t/4) := lt_of_not_ge fun h => hy (Or.inr h)
    have hd : A/2 ≤ b+eventCount S y := by
      linarith [(abs_lt.mp hz).1,mul_le_mul_of_nonneg_left hu hA'.le]
    have hg := fraction_deviation_lt (x := a+eventCount E y) (y := b+eventCount S y)
      hc hA' ht hu (by rwa [add_sub_add_left_eq_sub]) (by rw [hA,add_sub_add_left_eq_sub];rwa [hA] at hz)
    refine (measureReal_mono ?_).trans ((hk y).trans ?_)
    · intro z h
      change 2*t < |f z-(a+n*P.real E)/A| at h
      change t < |f z-(a+eventCount E y)/(b+eventCount S y)|
      linarith [abs_sub_le (f z) ((a+eventCount E y)/(b+eventCount S y)) ((a+n*P.real E)/A)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg t)])) (by norm_num)
  linarith [measureReal_union_le (μ := sampleLaw P n) (B E) (B S),
    hh E he (by linarith),hh S hs (by linarith)]

end NonparametricBayes
