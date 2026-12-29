/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.FractionalSequence
public import NonparametricBayes.Series.DensityWindows
public import NonparametricBayes.Series.WeakMoment

/-! # From stretched exponential tails to the fixed polynomial rate
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Equations (4)–(6), (13), and Theorem 1, PDF pp. 5–6.
The upper and lower tail powers can differ. The upper bound only
needs a finite second moment, derived here from the survival law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

open HeavyTailedSeries
open scoped Topology

variable {H : Measure ℝ} [IsProbabilityMeasure H] {p q c d D A B : ℝ}

theorem eventually_tail_clipping_le (hd : 0 < d) (hq : 0 < q) :
    ∀ᶠ x : ℝ in atTop, exp (-(d*x^q)) ≤ 1/x^3 := by
  have ht := (isLittleO_log_rpow_rpow_atTop (1:ℝ) hq).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < d/3))] with x hx h
  have he : log x ^ (1:ℝ) / x^q < d/3 := h
  rw [rpow_one,div_lt_div_iff₀ (by positivity) (by norm_num)] at he
  rw [exp_neg,inv_eq_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  push_cast
  linarith

theorem moment_ne_top (ha : 0 ≤ A) (hd : 0 < d) (hq : 0 < q)
    (hs : H.map Neg.neg = H)
    (ht : ∀ x : ℝ, B ≤ x → H (Ici x) ≤ ENNReal.ofReal (A*exp (-(d*x^q)))) :
    moment H 2 ≠ ∞ := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((eventually_tail_clipping_le hd hq).and
    ((eventually_ge_atTop B).and (eventually_ge_atTop 1)))
  let T := max K 1
  have hT : 1 ≤ T := le_max_right _ _
  have h₀ : 0 < T := by linarith
  refine weak_moment_ne_top (by positivity : 0 ≤ T^3+2*A) ?_ zero_lt_two (by norm_num : (2:ℝ) < 3)
  intro x hx
  have hp : 0 < x := by linarith
  rw [show x^(3:ℝ) = x^3 by norm_cast]
  by_cases h : x ≤ T
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr ((one_le_div (by positivity)).mpr
      ((pow_le_pow_left₀ hp.le h 3).trans (le_add_of_nonneg_right (by positivity)))))
  obtain ⟨he,hb,_⟩ := hK x ((le_max_left K 1).trans (le_of_not_ge h))
  have hv : exceed x ⊆ (Neg.neg ⁻¹' Ici x) ∪ Ici x := by
    intro y hy
    rcases lt_abs.mp (show x < |y| from hy) with h|h
    · exact .inr h.le
    exact .inl (show x ≤ -y by linarith)
  refine (measure_mono hv).trans ((measure_union_le _ _).trans ?_)
  rw [← Measure.map_apply measurable_neg measurableSet_Ici,hs]
  refine (add_le_add (ht _ hb) (ht _ hb)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_div]
  have hh := mul_le_mul_of_nonneg_left he ha
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ T^3/x^3))
  exact (add_le_add hh hh).trans_eq (by ring)

/-- The polynomial rate for truth smoothness `β` and prior smoothness `α`, when the power `p` of
the prior is fixed. -/
def fixedRate (p α β : ℝ) (n : ℕ) :=
  if β < α then (n:ℝ)^(-β/(2*β+p*(α-β)+1)) else (n:ℝ)^(-α/(2*α+1))

theorem rate_eq (p α β : ℝ) {n : ℕ} (hn : 0 < n) :
    fixedRate p α β n = scaleRate α (min α β) p n := by
  rw [scaleRate,dimension,effective,← rpow_mul (by positivity)]
  unfold fixedRate complexity
  split
  · next h =>
    rw [min_eq_right h.le];congr 1;ring
  next h =>
    rw [min_eq_left (le_of_not_gt h)];congr 1;ring

end NonparametricBayes.TemperedPosterior
