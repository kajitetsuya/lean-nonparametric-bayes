/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.TailInterpolation
public import NonparametricBayes.Series.WeakScaleChoice

/-! # High frequency probability under a weak first moment
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 1, PDF pp. 6–7. Integrating the remaining
likelihood power permits the more demanding flat scale n⁻².
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isProbabilityMeasure_scaleLaw isMarkovKernel_observe
    isMarkovKernel_reverseLaw isProbabilityMeasure_productPrior
  isMarkovKernel_productUpdate isMarkovKernel_dataLaw

variable {δ x t g v s A : ℝ} {H : Measure ℝ} [IsProbabilityMeasure H]

theorem lintegral_observe_le_highError (hd : 0 < δ) (hx : 1 ≤ x) (hv : 0 < v)
    (hh : WeakTail H A) (hs : |s| ≤ v*x^(-(1+2*δ))) (ht : |t*s| ≤ 1) (g : ℝ) :
    (∫⁻ y, reverseLaw (scaleLaw H s) t y (exceed (stretch δ*|g|+v)) ∂observe t g) ≤
      highError H A * ENNReal.ofReal (weakPrice δ x) := by
  have hp : 0 < x := by linarith
  have ha := zero_le_one.trans hh.1
  have hb : A*|s|/v ≤ A*x^(-(1+2*δ)) := by
    rw [div_le_iff₀ hv]
    exact (mul_le_mul_of_nonneg_left hs ha).trans_eq (by ring)
  let S := good (t*g) (deviation δ x)
  have hm : MeasurableSet S := measurableSet_good _ _
  rw [highError,add_mul,mul_assoc,← lintegral_add_compl _ hm.compl,compl_compl]
  apply add_le_add
  · refine le_trans (b := ∫⁻ _y in Sᶜ, (1:ℝ≥0∞) ∂observe t g)
      (lintegral_mono (fun _ => prob_le_one)) ?_
    rw [setLIntegral_const,one_mul,← noiseCost_eq hd hx]
    exact measure_observe_le_noiseCost _ _ (sqrt_nonneg _)
  refine (restricted_charge_le (H := H) hd hx hv ht g).trans (mul_le_mul' le_rfl ?_)
  refine (mul_le_mul' le_rfl
      ((hh.measure_scaleLaw_exceed_le _ hv).trans (ENNReal.ofReal_le_ofReal hb))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul ha,weakPrice,
    rpow_def_of_pos hp,rpow_def_of_pos hp,mul_left_comm,← exp_add]
  congr 3
  ring

def highBad (β d : ℝ) (n : ℕ) (g : ℕ → ℝ) :=
  exceptions (Ici (sobWindow β d n)) (fun i => exceed
    (stretch (slack β)*|g i|+tolerance β n i))

theorem eventually_weak_high_row_le {β d : ℝ} (hb : 0 < β) (hh : WeakTail H A) (g : ℕ → ℝ)
    {s : ℕ → ℕ → ℝ} (hs : TailWindow s β d) :
    ∀ᶠ n : ℕ in atTop,
      (∫⁻ y, productUpdate (productPrior H (s n)) (fun _ => √(n:ℝ)) y (highBad β d n g)
        ∂dataLaw (fun _ => √(n:ℝ)) g) ≤
      highError H A * ∑' i, ENNReal.ofReal (weakPrice (slack β) (max n (freq i))) := by
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with n hn hu
  let v := fun i => highError H A * ENNReal.ofReal (weakPrice (slack β) (max n (freq i)))
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n from hu
  have hδ := slack_pos hb
  refine le_trans (lintegral_dataLaw_le_tsum_indicator _ _ (fun _ => measurableSet_exceed _) v ?_)
      ?_
  · intro i hi
    have hx := hp.trans (le_max_left (n:ℝ) (freq i))
    refine lintegral_observe_le_highError hδ hx (tolerance_pos β n i) hh (hn i hi) ?_ (g i)
    have hz := zero_lt_one.trans_le hx
    have he : |s n i| ≤ (max (n:ℝ) (freq i))⁻¹ := by
      refine (hn i hi).trans ((mul_le_of_le_one_left (by positivity) (tolerance_le hb hu i)).trans ?_)
      rw [← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le hx (by linarith)
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans ?_
    rw [← div_eq_mul_inv,div_le_one hz]
    exact (sqrt_le_self_iff.mpr (Or.inr hp)).trans (le_max_left _ _)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i => by
    by_cases h : i ∈ Ici (sobWindow β d n) <;> simp [h,v]

end NonparametricBayes.HeavyTailedSeries
