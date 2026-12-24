/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.DensityExcess
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Positive log excess under an inverse-moment bound
GV (2017), (7.1) and Theorem 7.1, pp. 165–166.
Convergence of the densities need only hold under the target law.
One inverse moment of the approximants controls their small values.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

def clippedExcess (δ : ℝ) (r s : ℝ≥0∞) :=
  max (extraLogLoss r s - δ * (s⁻¹).toReal) 0

theorem clippedExcess_le {δ : ℝ} (hd : 0 < δ) (r : ℝ≥0∞)
    {s : ℝ≥0∞} (hs : s ∈ Ioo (0:ℝ≥0∞) ∞) :
    clippedExcess δ r s ≤ |Real.log r.toReal| + |Real.log δ| := by
  have hpos := ENNReal.toReal_pos hs.1.ne' hs.2.ne
  have h := Real.log_le_sub_one_of_pos (div_pos hd hpos)
  rw [Real.log_div hd.ne' hpos.ne',div_eq_mul_inv] at h
  unfold clippedExcess extraLogLoss
  rw [ENNReal.toReal_inv]
  refine max_le (sub_le_iff_le_add.mpr (max_le ?_ ?_)) (by positivity)
  · linarith [le_abs_self (Real.log r.toReal),neg_le_abs (Real.log δ)]
  positivity

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {r : X → ℝ≥0∞} {s : ℕ → X → ℝ≥0∞}

theorem extraLogLoss_eventually (hm : Measurable r) (hn : ∀ n, Measurable (s n))
    (hp : ∀ᵐ x ∂P, r x ∈ Ioo (0:ℝ≥0∞) ∞)
    (ht : ∀ n, ∀ᵐ x ∂P, s n x < ∞)
    (hi : Integrable (fun x => Real.log (r x).toReal) P)
    (he : ∀ n, (∫⁻ x, (s n x)⁻¹ ∂P) ≤ 1)
    (hc : ∀ᵐ x ∂P, Tendsto (fun n => s n x) atTop (𝓝 (r x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Integrable (fun x => extraLogLoss (r x) (s n x)) P ∧
      (∫ x, extraLogLoss (r x) (s n x) ∂P) < ε := by
  let δ := ε/2
  have hd : 0 < δ := half_pos hε
  let f := fun n x => clippedExcess δ (r x) (s n x)
  have hf (n) : Measurable (f n) := by unfold f clippedExcess extraLogLoss;fun_prop
  have hb := hi.abs.add (integrable_const |Real.log δ|)
  have hz (n) : ∀ᵐ x ∂P, (s n x)⁻¹ < ∞ :=
    ae_lt_top (hn n).inv ((he n).trans_lt ENNReal.one_lt_top).ne
  have hbound (n) : ∀ᵐ x ∂P, ‖f n x‖ ≤ |Real.log (r x).toReal| + |Real.log δ| := by
    filter_upwards [hz n,ht n] with x hx hy
    rw [Real.norm_of_nonneg (show 0 ≤ f n x from le_max_right _ _)]
    exact clippedExcess_le hd _ ⟨ENNReal.inv_lt_top.mp hx,hy⟩
  have hlim : ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 0) := by
    filter_upwards [hp,hc,ae_all_iff.mpr ht] with x hx hy hh
    have hu := extraLogLoss_tendsto hx (Eventually.of_forall hh) hy.liminf_eq.ge
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => le_max_right _ _) ?_
    exact fun _ => max_le (sub_le_self _ (by positivity)) (le_max_right _ _)
  have hconv := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => 0)
    (fun x => |Real.log (r x).toReal| + |Real.log δ|) (fun n => (hf n).aestronglyMeasurable)
      hb hbound hlim
  rw [integral_zero] at hconv
  filter_upwards [hconv.eventually (gt_mem_nhds hd)] with n hsmall
  have hf' := Integrable.mono' hb (hf n).aestronglyMeasurable (hbound n)
  have hm' : Measurable (fun x => (s n x)⁻¹) := (hn n).inv
  have hv := integrable_toReal_of_lintegral_ne_top hm'.aemeasurable ((he n).trans_lt ENNReal.one_lt_top).ne
  have hu (x) : extraLogLoss (r x) (s n x) ≤ f n x + δ * ((s n x)⁻¹).toReal :=
    sub_le_iff_le_add.mp (le_max_left _ _)
  have hg := hf'.add (hv.const_mul δ)
  have hj : Integrable (fun x => extraLogLoss (r x) (s n x)) P := by
    refine Integrable.mono' hg (by unfold extraLogLoss;fun_prop) ?_
    exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (show 0 ≤ extraLogLoss (r x) (s n x) from le_max_right _ _)];exact hu x
  refine ⟨hj,lt_of_le_of_lt (integral_mono hj hg hu) ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hf' (hv.const_mul δ),integral_const_mul,integral_toReal hm'.aemeasurable (hz n)]
  have hh := ENNReal.toReal_mono ENNReal.one_ne_top (he n)
  rw [ENNReal.toReal_one] at hh
  change (∫ x, f n x ∂P) < δ at hsmall
  linarith [mul_le_mul_of_nonneg_left hh hd.le,show δ = ε/2 from rfl]

end NonparametricBayes
