/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocationExperiment
public import NonparametricBayes.Semiparametric.NormalSeparation

/-! # The unscaled score yields asymptotically maximal total variation
GV (2017), Theorems 12.8–9, pp. 371–376. The sampling score is exactly standard normal. It is the displacement of the target on the printed scale.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

theorem noise_tendsto :
    Tendsto (fun s : ℝ => (var s 1:ℝ)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
  change Tendsto (fun s => spread s 1 ^ 2) atTop (𝓝 0)
  simpa [spread] using h.pow 2

theorem tendsto_tvDist_unscaledKernel {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun s : ℝ => tvDist (exactPosterior s (s⁻¹*z)) (unscaledKernel s (s⁻¹*z))) atTop
      (𝓝 2) := by
  have hg : Tendsto (fun s => s*(s⁻¹*z)) atTop (𝓝 z) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    rw [mul_inv_cancel_left₀ hs.ne']
  have hx : Tendsto (fun s => shrinkMean 0 1 (var s 1) (s⁻¹*z)) atTop (𝓝 0) := by
    have hw := (tendsto_const_nhds (x := (1:ℝ))).div (noise_tendsto.const_add 1) (by norm_num)
    simpa [shrinkMean,shrinkage] using hw.mul
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const z)
  have hy : Tendsto (fun s => (shrinkVariance 1 (var s 1):ℝ)) atTop (𝓝 0) := by
    simpa [shrinkVariance] using! noise_tendsto.div (noise_tendsto.const_add 1) (by norm_num)
  refine tendsto_tvDist_gaussianReal (v := fun s => shrinkVariance 1 (var s 1))
      (w := fun s => var s 1)
    hx hg hz.symm hy noise_tendsto ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have h := var_pos hs one_pos
  exact ⟨by unfold shrinkVariance;positivity,h.ne'⟩

theorem tendsto_meanTV_unscaledKernel :
    Tendsto (fun s : ℝ => meanTV (nullLaw s) (exactPosterior s) (unscaledKernel s)) atTop
      (𝓝 2) := by
  let f := fun s z : ℝ => tvDist (exactPosterior s (s⁻¹*z)) (unscaledKernel s (s⁻¹*z))
  have hm (s : ℝ) : Measurable (f s) :=
    (measurable_variation (exactPosterior s) (unscaledKernel s)).comp
      (measurable_const.mul measurable_id)
  have hp : NullSingletonClass prior := nullSingletonClass_gaussianReal one_ne_zero
  have ht : ∀ᵐ z ∂prior, Tendsto (fun s => f s z) atTop (𝓝 (2:ℝ)) := by
    filter_upwards [prior.ae_ne 0] with z hz
    exact tendsto_tvDist_unscaledKernel hz
  have he : ∀ᶠ s in atTop, ∀ᵐ z ∂prior, ‖f s z‖ ≤ 2 := by
    filter_upwards with s
    filter_upwards with z
    unfold f
    rw [Real.norm_of_nonneg tvDist_nonneg]
    exact tvDist_le_add.trans_eq (by rw [probReal_univ,probReal_univ];norm_num)
  have hu := tendsto_integral_filter_of_dominated_convergence (μ := prior) (F := f)
    (f := fun _ => (2:ℝ)) (fun _ => (2:ℝ)) (.of_forall fun s => (hm s).aestronglyMeasurable)
    he (integrable_const _) ht
  rw [integral_const,probReal_univ,one_smul] at hu
  refine hu.congr fun s => ?_
  rw [meanTV,← nullLaw_scale_eq,integral_map (by fun_prop)
    (measurable_variation _ _).aestronglyMeasurable]

theorem one_div_le_meanTV (s : ℝ) (hs : 0 < s) (m : ℝ → ℝ) (hm : Measurable m) :
    1/25 ≤ meanTV (nullLaw s) (exactPosterior s)
      (normalKernel hm (measurable_const (a := var s (1/2)))) := by
  have hv := var_pos hs one_pos
  have hw := var_pos hs (by norm_num : (0:ℝ) < 1/2)
  have he : 2*(shrinkVariance 1 (var s 1):ℝ) ≤ (var s (1/2):ℝ) := by
    have h : (shrinkVariance 1 (var s 1):ℝ) ≤ var s 1 := by
      simp only [shrinkVariance,NNReal.coe_div,NNReal.coe_one,
        NNReal.coe_add,one_mul]
      exact div_le_self (by positivity) (by simp)
    rw [show (var s (1/2):ℝ) = 2*(var s 1:ℝ) by
          rw [variance_eq (by norm_num),variance_eq one_pos];ring]
    linarith
  have hn := variation_integrable (exactPosterior s)
    (normalKernel hm (measurable_const (a := var s (1/2)))) (nullLaw s)
  refine le_trans (le_of_eq ?_) (integral_mono (integrable_const (1/25:ℝ)) hn ?_)
  · rw [integral_const,probReal_univ,one_smul]
  intro y
  exact one_div_le_tvDist_gaussianReal _ _ (by unfold shrinkVariance;positivity) hw.ne' he

end NonparametricBayes.LocalAsymptoticNormality
