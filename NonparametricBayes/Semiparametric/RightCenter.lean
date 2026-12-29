/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocationWindow
public import NonparametricBayes.Semiparametric.LocalComparison

/-! # Expected-TV consistency at the correctly rescaled score
GV (2017), Checks on Theorems 12.8–9, pp. 371–376. The same prior, data, and posterior that give maximal loss at the printed center also have vanishing loss at the corrected one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

theorem tvDist_gaussianPosterior_le (y : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    tvDist (gaussianPosterior 0 1 v y) (gaussianObservation v y) ≤
      2*√((v:ℝ)*(y^2+4)) := by
  have hw : shrinkVariance 1 v ≠ 0 := by unfold shrinkVariance;positivity
  have h₀ : 0 < (v:ℝ) := hv
  let w : ℝ := shrinkVariance 1 v
  have he : w = v / (1+(v:ℝ)) := by simp [w,shrinkVariance]
  have hw₀ : 0 ≤ w := by unfold w;positivity
  have h₁ : w ≤ v := he.le.trans (div_le_self h₀.le (by simp))
  have h₂ : v-w ≤ (v:ℝ)^2 := by
    rw [he]
    field_simp
    nlinarith [pow_nonneg h₀.le 3]
  have hm : shrinkMean 0 1 v y-y = -(w*y) := by
    rw [he]
    simp only [shrinkMean,shrinkage,zero_add,sub_zero,NNReal.coe_one]
    field_simp
    ring
  have ha : (√w-√(v:ℝ))^2 ≤ (v:ℝ)-w := by
    nlinarith [sq_sqrt hw₀,sq_sqrt h₀.le,
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₁) (sqrt_nonneg w)]
  have hb : (v:ℝ) ≤ (√w+√(v:ℝ))^2 := by
    nlinarith [sq_sqrt h₀.le,sqrt_nonneg w,sqrt_nonneg (v:ℝ)]
  have ht := tvDist_le_hellinger (gaussianReal (shrinkMean 0 1 v y) (shrinkVariance 1 v))
    (gaussianReal y v)
  refine (ht.1.trans ht.2).trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt ((toReal_hellingerSq_le _ _ hw hv.ne').trans ?_)) (by norm_num))
  rw [div_le_iff₀ (by positivity),hm,neg_sq,mul_pow]
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw₀ h₁ 2) (sq_nonneg y)
  have h₄ := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (v:ℝ)*(y^2+4))
  change (w^2*y^2+4*(√w-√(v:ℝ))^2) ≤ (v:ℝ)*(y^2+4)*(√w+√(v:ℝ))^2
  linarith

theorem tendsto_tvDist_exactPosterior_inv_mul (z : ℝ) :
    Tendsto (fun s : ℝ => tvDist (exactPosterior s (s⁻¹*z))
      (gaussianObservation (var s 1) (s⁻¹*z))) atTop (𝓝 0) := by
  have hx := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const z
  have he := (noise_tendsto.mul ((hx.pow 2).add_const 4)).sqrt.const_mul 2
  simp only [zero_mul,sqrt_zero,mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => tvDist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact tvDist_gaussianPosterior_le _ (var_pos hs one_pos)

theorem tendsto_right_mean :
    Tendsto (fun s : ℝ => meanTV (nullLaw s) (exactPosterior s)
      (comparison 0 s 1 (show Measurable (fun y : ℝ => s*y) by fun_prop))) atTop (𝓝 0) := by
  let f := fun s z : ℝ => tvDist (exactPosterior s (s⁻¹*z))
    (gaussianObservation (var s 1) (s⁻¹*z))
  have hm (s : ℝ) : Measurable (f s) :=
    (measurable_variation (exactPosterior s) (gaussianObservation (var s 1))).comp
      (measurable_const.mul measurable_id)
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := prior)
    (F := f) (f := fun _ => (0:ℝ)) (fun _ => (2:ℝ))
    (.of_forall fun s => (hm s).aestronglyMeasurable)
    (.of_forall fun s => ae_of_all _ fun z => by
      unfold f
      rw [Real.norm_of_nonneg tvDist_nonneg]
      exact tvDist_le_add.trans_eq (by rw [probReal_univ,probReal_univ];norm_num))
    (integrable_const 2) (ae_of_all _ tendsto_tvDist_exactPosterior_inv_mul)
  rw [integral_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [meanTV,← nullLaw_scale_eq,integral_map (by fun_prop)
    (measurable_variation _ _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [comparison_apply,target,location,zero_add,mul_one,mul_div_cancel_left₀ _ hs.ne']
  rfl

end NonparametricBayes.LocalAsymptoticNormality
