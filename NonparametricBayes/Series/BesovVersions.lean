/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovSupport
public import NonparametricBayes.Contraction.NullPrior

/-! # Every posterior version for finite-energy truths
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 3, PDF p. 11 and model (2), p. 4. The unrestricted
coefficient result uses the specified product posterior. Finite
energy of the truth identifies all versions under sampling.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

open HeavyTailedSeries
open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_dataLaw isMarkovKernel_productUpdate
  isMarkovKernel_sample isMarkovKernel_posterior

theorem measurableSet_setOf_boundedSeries : MeasurableSet {f | boundedSeries f} := by
  have he : {f | boundedSeries f} =
      {f : Coeff | ∃ m : ℕ, ∀ i, |f i| ≤ (m+1:ℝ)*weakPrice 1 (frequency i)} := by
    ext f
    constructor
    · rintro ⟨M,_,h⟩
      obtain ⟨m,hm⟩ := exists_nat_gt M
      exact ⟨m,fun i => (h i).trans (mul_le_mul_of_nonneg_right (by linarith)
        (weakPrice_pos i).le)⟩
    rintro ⟨m,h⟩
    exact ⟨(m:ℝ)+1,by simp,h⟩
  rw [he]
  simp only [ofPred_exists,ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (by fun_prop) measurable_const

variable {H : Measure ℝ} [IsProbabilityMeasure H] {A : ℝ} {g : Coeff}
    {n : ℕ} {R : Kernel Coeff Coeff} [IsMarkovKernel R]

theorem absolutelyContinuous_sample (hh : WeakTail H A) (hg : seriesPower 2 g ≠ ∞) (n : ℕ) :
    sample n g ≪ sample n ∘ₘ Measure.infinitePi (productPrior H scale) := by
  have hu (i : Index) : |(fun _ : Index => √(n:ℝ)) i| ≤ √(n:ℝ) :=
    (abs_of_nonneg (sqrt_nonneg _)).le
  apply absolutelyContinuous_bind_of_mass
  intro hz
  obtain ⟨f,hf,he⟩ :=
      ((ae_boundedSeries_prior_domain hh).and (measure_eq_zero_iff_ae_notMem.mp hz)).exists
  exact he (absolutelyContinuous_dataLaw _
      (energy_ne_top (by norm_num) le_rfl hf.seriesPower_ne_top hu)
    (energy_ne_top (by norm_num) le_rfl hg hu))

theorem ae_boundedSeries_posterior_domain (hh : WeakTail H A) (hg : seriesPower 2 g ≠ ∞)
    (hr : IsPosterior (Measure.infinitePi (productPrior H scale)) (sample n) R) :
    ∀ᵐ y ∂sample n g, ∀ᵐ f ∂R y, boundedSeries f := by
  have hz :=
      hr.ae_null_set_eq_zero (absolutelyContinuous_sample hh hg n)
        measurableSet_setOf_boundedSeries.compl
    (ae_iff.mp (ae_boundedSeries_prior_domain hh))
  exact hz.mono fun _ h => ae_iff.mpr h

theorem version_eq (hh : WeakTail H A) (hg : seriesPower 2 g ≠ ∞)
    (hr : IsPosterior (Measure.infinitePi (productPrior H scale)) (sample n) R) :
    R =ᵐ[sample n g] posterior H n :=
  hr.ae_eq (isPosterior_infinitePi _ _) (absolutelyContinuous_sample hh hg n)

theorem contraction_all_versions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s p P C D q M : ℝ} {ψ : Option Wave → E}
    (hs : 0 < s) (hp : 1 ≤ p) (hl : 1 ≤ P)
    (he : 0 < residual s p P) (hg : Envelope s p M g) (hψ : Synthesis ψ P D)
    (hf : IntervalFloor H C q) (hc : 0 ≤ C) (hq : 1 ≤ q) (hh : WeakTail H A)
    (hu : seriesPower 2 g ≠ ∞) (F : ℕ → Kernel Coeff Coeff) [∀ m, IsMarkovKernel (F m)]
    (hr : ∀ᶠ m in atTop, IsPosterior (Measure.infinitePi (productPrior H scale)) (sample m) (F m)) :
    Tendsto (fun m => ∫⁻ y, F m y (lossEvent ψ g (target q (rate s p P) m)) ∂sample m g)
      atTop (𝓝 0) := by
  refine (tendsto_all_zones hs hp hl he hg hψ hf hc hq hh).congr' ?_
  filter_upwards [hr] with m h
  refine lintegral_congr_ae ?_
  filter_upwards [version_eq hh hu h] with y hy
  rw [hy]

end NonparametricBayes.BesovSeries
