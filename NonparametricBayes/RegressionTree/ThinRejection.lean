/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.ThinSchedule

/-! # Fixed smoothness obstruction under full compact variance support
Jeong and Ročková, arXiv:2008.06620v5, Theorem 4, PDF p. 35 and Appendix A.5, p. 57. For iid
Gaussian regression only the bounded population witness and the
variance marginal matter. The mean prior can vary arbitrarily.
Posterior versions are quantified before the sampling law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open Hellinger
open scoped Topology

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {prior : Measure Θ} [IsProbabilityMeasure prior]
    {n : ℕ} {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X) Θ} [IsMarkovKernel R]

theorem lintegral_sampleLaw_le_quadraticError (hR : IsPosterior prior K R) {W A : Set Θ}
    (hw : MeasurableSet W)
    (hm : prior W = 1) {C : ℝ} (hc : 0 < C) (hn : 0 < n)
    (hi : ∀ θ ∈ W, ∃ Q : Measure X, ∃ _ : IsProbabilityMeasure Q, K θ = sampleLaw Q n ∧
      InKLRegion P Q (ENNReal.ofReal C) (ENNReal.ofReal C))
    (ha : MeasurableSet A) (hp : prior A ≤ ENNReal.ofReal (exp (-(4*(n*C))))) :
    (∫⁻ y, R y A ∂sampleLaw P n) ≤ quadraticError (n*C) := by
  have ht : 0 < (n:ℝ)*C := by positivity
  refine hR.individual_quadratic_le (S := Aᶜ) ha hw ht ?_ ?_ (by rwa [compl_compl]) prob_le_one ?_
  · rw [hm];exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
  · intro θ hθ
    obtain ⟨Q,hQ,hk,hh⟩ := hi θ hθ
    have he := exists_iid_information hc.le n hh
    unfold centeredLogMoment at he ⊢
    rwa [hk]
  exact ⟨0,measurable_const,fun _ => bot_le,by simp,fun _ h => (h.2 h.1).elim⟩

variable {G : Measure X} [IsProbabilityMeasure G]
    {a b M : ℝ} {m : X → ℝ}

theorem inKLRegion_compact_witness (hf : Measurable m) {f : X → ℝ} (hg : Measurable f)
    (ha : 0 < a) (hs : (1:ℝ) ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc a b)
    (hM : ∀ᵐ x ∂G, |m x - f x| ≤ M) :
    let C := 1 + populationCost a b M*(M^2 + (1+b)^2)
    InKLRegion (regressionLaw G hf (fixedNoiseVariance 1))
      (regressionLaw G hg (fixedNoiseVariance t)) (ENNReal.ofReal C) (ENNReal.ofReal C) := by
  intro C
  have hp : 0 ≤ populationCost a b M := add_nonneg (scaleCost_nonneg _ _) (by positivity)
  have hu : 0 < C := by unfold C;positivity
  refine inKLRegion_population_witness hf hg hM ha hs ht hu ?_
  have hd : designError G m f ≤ M^2 := by
    have h := integral_mono_ae (bounded_integrable hf hg hM) (integrable_const (M^2))
      (hM.mono fun x hx => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
    simpa [designError] using h
  have he : (1-t)^2 ≤ (1+b)^2 := by
    have hu : |1-t| ≤ 1+b := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1,hs.2]⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add hd he) hp)
    (lt_add_of_pos_left _ zero_lt_one)

theorem posterior_true_variance_tendsto_zero {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)]
    {prior : ∀ n, Measure (Θ n)} [∀ n, IsProbabilityMeasure (prior n)]
    {K : ∀ n, Kernel (Θ n) (Fin n → X × ℝ)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin n → X × ℝ) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ᶠ n in atTop, IsPosterior (prior n) (K n) (R n))
    (hf : Measurable m) (ha : 0 < a) (hs : (1:ℝ) ∈ Icc a b)
    (W : ∀ n, Set (Θ n)) (q : ∀ n, Θ n → X → ℝ) (v : ∀ n, Θ n → ℝ)
    (hq : ∀ n θ, Measurable (q n θ)) (hv : ∀ n, Measurable (v n))
    (hw : ∀ᶠ n in atTop, MeasurableSet (W n) ∧ prior n (W n) = 1 ∧
      ∀ θ ∈ W n, v n θ ∈ Icc a b ∧ (∀ᵐ x ∂G, |m x-q n θ x| ≤ M) ∧
        K n θ = sampleLaw (regressionLaw G (hq n θ) (fixedNoiseVariance (v n θ))) n)
    {l u : ℝ} (hl : l < 1) (hu : 1 < u)
    (hm : ∀ᶠ n in atTop, (prior n).map (fun θ => (v n θ)^2) = variancePrior l u)
    {B : ℝ} (hb : 0 < B) :
    Tendsto (fun n => ∫⁻ y, R n y {θ | |(v n θ)^2-1| ≤ B*oneRate n}
      ∂sampleLaw (regressionLaw G hf (fixedNoiseVariance 1)) n) atTop (𝓝 0) := by
  let C := 1 + populationCost a b M*(M^2 + (1+b)^2)
  have hp : 0 ≤ populationCost a b M := add_nonneg (scaleCost_nonneg _ _) (by positivity)
  have hc : 0 < C := by unfold C;positivity
  have hr : ∀ᶠ n in atTop, 0 < B*oneRate n := by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hh := log_pos (by exact_mod_cast hn : 1 < (n:ℝ))
    unfold oneRate;positivity
  refine tendsto_quadratic ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hc) ?_
  filter_upwards
      [hR,hw,hm,
        eventually_measure_variancePrior_nearOne_le (hl.trans hu) hc hr (tendsto_oneRate_pow B),
    eventually_gt_atTop (0:ℕ)] with n h hs' hm' hh hn
  have hv' : Measurable fun θ => (v n θ)^2 := (hv n).pow_const 2
  rw [← hm',Measure.map_apply hv' (measurableSet_nearOne _)] at hh
  refine lintegral_sampleLaw_le_quadraticError h hs'.1 hs'.2.1 hc hn ?_
      (hv' (measurableSet_nearOne _)) hh
  intro θ hθ
  obtain ⟨ht,hM,hk⟩ := hs'.2.2 θ hθ
  exact ⟨_,inferInstance,hk,inKLRegion_compact_witness hf (hq n θ) ha hs ht hM⟩

end NonparametricBayes.RegressionTree
