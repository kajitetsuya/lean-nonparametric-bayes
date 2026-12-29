/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitCost
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # From expected split risk to posterior variation
GV (2017), Theorem 7.16, pp. 175–176. Only marginal
second moments matter. No independence assumption is needed
across nodes under the distribution of the random tree.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace NonparametricBayes

theorem binaryGap_bounds {t u : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    0 ≤ binaryGap t u ∧ binaryGap t u ≤ 2*|t-u| ∧
    binaryGap t u ≤ 8*(t-1/2)^2 + 8*(t-u)^2 := by
  have h1 := splitGap_mem_Icc_zero ht.1 hu.1
  have h2 := splitGap_mem_Icc_zero (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2)
  refine ⟨add_nonneg h1.1 h2.1,?_,?_⟩
  · unfold binaryGap
    rw [two_mul]
    exact add_le_add h1.2 (h2.2.trans_eq (by rw [sub_sub_sub_cancel_left,abs_sub_comm]))
  unfold binaryGap
  linarith [splitGap_midpoint_le ht.1 hu.1,
    splitGap_midpoint_le (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2)]

theorem measurable_binaryGap (t : ℝ) : Measurable (binaryGap t) := by
  unfold binaryGap splitGap
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {u : Ω → ℝ} {t : ℝ}

def meanGap (ν : Measure Ω) (t : ℝ) (u : Ω → ℝ) :=
  ∫ x, binaryGap t (u x) ∂ν

def splitRisk (ν : Measure Ω) (t : ℝ) (u : Ω → ℝ) :=
  ∫ x, (t-u x)^2 ∂ν

variable [IsProbabilityMeasure ν]

theorem split_integrable (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable u)
    (hu : ∀ᵐ x ∂ν, u x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => binaryGap t (u x)) ν ∧ Integrable (fun x => (t-u x)^2) ν := by
  have hv : ∀ᵐ x ∂ν, |t-u x| ≤ 1 := by
    filter_upwards [hu] with x hx
    exact abs_le.mpr ⟨by linarith [ht.1,hx.2],by linarith [ht.2,hx.1]⟩
  constructor
  · refine Integrable.of_bound ((measurable_binaryGap t).comp hm).aestronglyMeasurable 2 ?_
    filter_upwards [hu,hv] with x hx hy
    rw [Real.norm_of_nonneg (binaryGap_bounds ht hx).1]
    linarith [(binaryGap_bounds ht hx).2.1]
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [hv] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2

omit [IsProbabilityMeasure ν] in
theorem meanGap_nonneg (ht : t ∈ Icc (0:ℝ) 1) (hu : ∀ᵐ x ∂ν, u x ∈ Icc (0:ℝ) 1) :
    0 ≤ meanGap ν t u :=
  integral_nonneg_of_ae (hu.mono fun _ h => (binaryGap_bounds ht h).1)

theorem meanGap_le (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable u)
    (hu : ∀ᵐ x ∂ν, u x ∈ Icc (0:ℝ) 1) :
    meanGap ν t u ≤ 8*(t-1/2)^2 + 8*splitRisk ν t u := by
  obtain ⟨h1,h2⟩ := split_integrable ht hm hu
  have h := integral_mono_ae h1 ((integrable_const (8*(t-1/2)^2)).add (h2.const_mul 8))
    (hu.mono fun _ hx => (binaryGap_bounds ht hx).2.2)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (h2.const_mul _), integral_const,probReal_univ,one_smul,
    integral_const_mul] at h
  exact h

theorem meanGap_le_risk (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable u)
    (hu : ∀ᵐ x ∂ν, u x ∈ Icc (0:ℝ) 1) {a : ℝ} (ha : 0 < a) :
    meanGap ν t u ≤ a + splitRisk ν t u / a := by
  obtain ⟨h1,h2⟩ := split_integrable ht hm hu
  have h := integral_mono_ae h1 ((integrable_const a).add (h2.div_const a)) (by
    filter_upwards [hu] with x hx
    refine (binaryGap_bounds ht hx).2.1.trans ?_
    change 2*|t-u x| ≤ a + (t-u x)^2/a
    rw [← sub_le_iff_le_add',le_div_iff₀ ha]
    nlinarith [sq_nonneg (a-|t-u x|),sq_abs (t-u x)])
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (h2.div_const _),integral_const,probReal_univ,one_smul,
    integral_div] at h
  exact h

theorem meanGap_tendsto {V : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (V n)]
    (ht : t ∈ Icc (0:ℝ) 1) (hm : Measurable u)
    (hu : ∀ n, ∀ᵐ x ∂V n, u x ∈ Icc (0:ℝ) 1)
    (h : Tendsto (fun n => splitRisk (V n) t u) atTop (𝓝 0)) :
    Tendsto (fun n => meanGap (V n) t u) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => .of_forall fun n => ha.trans_le (meanGap_nonneg ht (hu n)),?_⟩
  intro b hb
  have ht' := h.div_const (b/2)
  rw [zero_div] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds (half_pos hb))] with n hn
  exact lt_of_le_of_lt (meanGap_le_risk ht hm (hu n) (half_pos hb))
    (by change splitRisk (V n) t u / (b/2) < b/2 at hn; linarith)

end NonparametricBayes
