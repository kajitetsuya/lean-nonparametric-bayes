/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.HeavyProduct
public import NonparametricBayes.Mixture.BroadGaussian

/-! # Budgeting local errors in product experiments
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–3, PDF pp. 7–10. On a good coordinate event
any nonnegative charge can replace a coordinate failure indicator.
All coordinates may be treated simultaneously, including infinitely
many high frequencies.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw isMarkovKernel_dataLaw
    isMarkovKernel_productUpdate

def noiseCost (a : ℝ) := ENNReal.ofReal (2*exp (-(a^2)/2))

theorem measure_observe_le_noiseCost (t g : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    observe t g (good (t*g) a)ᶜ ≤ noiseCost a := by
  have he : (good (t*g) a)ᶜ = (fun y => y-t*g) ⁻¹' (Icc (-a) a)ᶜ := by
    ext y
    simp [good,abs_le,add_comm]
  rw [he,observe_apply,← Measure.map_apply (by fun_prop) measurableSet_Icc.compl,
    gaussianReal_map_sub_const,sub_self,← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [measureReal_def] using gaussian_two_tails_le (v := 1) (by norm_num) ha

variable {I : Type*} [Countable I] {M : I → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {t g : I → ℝ} {A : Set (I → ℝ)}

theorem lintegral_dataLaw_le_tsum (ha : MeasurableSet A) (G : I → ℝ → ℝ → ℝ≥0∞)
    (hm : ∀ i, Measurable (Function.uncurry (G i))) (v : I → ℝ≥0∞)
    (hc : ∀ y f : I → ℝ, f ∈ A → 1 ≤ ∑' i, G i (y i) (f i))
    (hv : ∀ i, (∫⁻ z, ∫⁻ u, G i z u ∂reverseLaw (M i) (t i) z ∂observe (t i) (g i)) ≤ v i) :
    (∫⁻ y, productUpdate M t y A ∂dataLaw t g) ≤ ∑' i, v i := by
  let F := fun i (y f : I → ℝ) => G i (y i) (f i)
  have hf (i) : Measurable (Function.uncurry (F i)) :=
    (hm i).comp (show Measurable (fun z : (I → ℝ) × (I → ℝ) => (z.1 i,z.2 i)) by fun_prop)
  have he (y : I → ℝ) : productUpdate M t y A ≤
      ∑' i, ∫⁻ f, F i y f ∂productUpdate M t y := by
    rw [← lintegral_indicator_one ha,← lintegral_tsum (f := fun i => F i y)
      (fun i => ((hf i).comp measurable_prodMk_left).aemeasurable)]
    refine lintegral_mono fun f => ?_
    by_cases h : f ∈ A
    · rw [indicator_of_mem h];exact hc y f h
    rw [indicator_of_notMem h];exact bot_le
  refine (lintegral_mono he).trans ?_
  rw [lintegral_tsum (f := fun i y => ∫⁻ f, F i y f ∂productUpdate M t y)
    (fun i => ((hf i).lintegral_kernel_prod_right (κ := productUpdate M t)).aemeasurable)]
  exact tsum_le_tsum fun i => (lintegral_dataLaw_eq_lintegral_observe M t g i (hm i)).trans_le
      (hv i)

theorem good_charge_le (ha : MeasurableSet A) (a : I → ℝ) (hp : ∀ i, 0 ≤ a i)
    (G : I → ℝ → ℝ≥0∞) (hm : ∀ i, Measurable (G i)) (v : I → ℝ≥0∞)
    (hc : ∀ f ∈ A, 1 ≤ ∑' i, G i (f i))
    (hv : ∀ i, (∫⁻ z in good (t i*g i) (a i),
      ∫⁻ u, G i u ∂reverseLaw (M i) (t i) z ∂observe (t i) (g i)) ≤ v i) :
    (∫⁻ y, productUpdate M t y A ∂dataLaw t g) ≤ ∑' i, (noiseCost (a i)+v i) := by
  let S := fun i => good (t i*g i) (a i)
  let F (i : I) (z u : ℝ) := if z ∈ S i then G i u else (1 : ℝ≥0∞)
  have hs (i) : MeasurableSet (S i) := measurableSet_good _ _
  refine lintegral_dataLaw_le_tsum ha F (fun i =>
    Measurable.ite (measurable_fst (hs i)) ((hm i).comp measurable_snd) measurable_const)
    (fun i => noiseCost (a i)+v i) ?_ ?_
  · intro y f h
    by_cases hy : ∀ i, y i ∈ S i
    · simpa [F,hy] using hc f h
    push Not at hy
    obtain ⟨i,hi⟩ := hy
    exact le_trans (by simp [F,hi]) (le_tsum (f := fun j => F j (y j) (f j)) i)
  intro i
  rw [← lintegral_add_compl _ (hs i).compl,compl_compl]
  refine add_le_add ?_ (le_trans ?_ (hv i))
  · refine le_trans (b := ∫⁻ _z in (S i)ᶜ, (1:ℝ≥0∞) ∂observe (t i) (g i))
      (setLIntegral_mono' (hs i).compl fun z hz => ?_) ?_
    · have hh : z ∉ S i := hz
      simp [F,hh]
    rw [setLIntegral_const,one_mul]
    exact measure_observe_le_noiseCost _ _ (hp i)
  exact setLIntegral_mono' (hs i) fun z hz => by simp [F,hz]

end NonparametricBayes.HeavyTailedSeries
