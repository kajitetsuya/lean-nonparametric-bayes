/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.PivotCoverage

/-! # Shift and rescale at two different rates
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF p. 20, equations (27)–(29). Write a for the ratio of posterior to sampling precision scales, √α in the paper.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

def scaled (s m : ℝ) (x : ℝ) := s*(x-m)

theorem scaled_measurable (s m : ℝ) : Measurable (scaled s m) := by unfold scaled;fun_prop

def corrected (P : Measure ℝ) (a c p : ℝ) := c+a*(inverseCDF P p-c)

theorem correction_eq (P : Measure ℝ) (s m a c p : ℝ) :
    scaled s m (corrected P a c p) =
      scaled (s*a) m (inverseCDF P p)+(1-a)*scaled s m c := by
  unfold scaled corrected;ring

theorem corrected_mono (P : Measure ℝ) [IsProbabilityMeasure P]
    {a p q : ℝ} (ha : 0 ≤ a) (c : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (h : p ≤ q) : corrected P a c p ≤ corrected P a c q := by
  have he :=
      (inverseCDF_le_iff_le_cdf P hp _).mpr (h.trans ((inverseCDF_le_iff_le_cdf P hq _).mp le_rfl))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right he c) ha)

variable {I : Type*} {l : Filter I} {P : I → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    {s a m c : I → ℝ} {v : ℝ≥0} {p : ℝ}

/-- The laws `P i`, centered at `m i` and scaled by `s i * a i`, converge weakly to the centered
normal law with variance `v`. -/
def shapeLimit (l : Filter I) (P : I → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (s a m : I → ℝ) (v : ℝ≥0) :=
  Tendsto (fun i => law (P i) (scaled_measurable (s i*a i) (m i))) l (𝓝 (centered v))

theorem shapeLimit.tendsto_quantiles (h : shapeLimit l P s a m v)
    (hv : 0 < v) (hs : ∀ᶠ i in l, 0 < s i) (ha : ∀ᶠ i in l, 0 < a i)
    (hp : p ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun i => scaled (s i*a i) (m i) (inverseCDF (P i) p)) l
      (𝓝 (inverseCDF (gaussianReal 0 v) p)) := by
  unfold shapeLimit at h
  refine (tendsto_inverseCDF h (gaussianReal_absolutelyContinuous 0 hv.ne')
    (gaussianReal_absolutelyContinuous' 0 hv.ne') hp).congr' ?_
  filter_upwards [hs,ha] with i hi hj using inverseCDF_eq_inverseCDF_sub _ (mul_pos hi hj) (m i) hp

theorem shapeLimit.tendsto_correct (h : shapeLimit l P s a m v)
    (hv : 0 < v) (hs : ∀ᶠ i in l, 0 < s i) (ha : ∀ᶠ i in l, a i ∈ Ioc (0:ℝ) 1)
    (hc : Tendsto (fun i => scaled (s i) (m i) (c i)) l (𝓝 0))
    (hp : p ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun i => scaled (s i) (m i) (corrected (P i) (a i) (c i) p)) l
      (𝓝 (inverseCDF (gaussianReal 0 v) p)) := by
  have ht := h.tendsto_quantiles hv hs (ha.mono fun _ h₀ => h₀.1) hp
  have he : Tendsto (fun i => (1-a i)*scaled (s i) (m i) (c i)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mp hc) (.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [ha] with i hi
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hi.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hi.1.le)
  simp_rw [correction_eq]
  simpa only [add_zero] using ht.add he

end NonparametricBayes.FractionalPosterior
