/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Disintegration
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Posterior probabilities at observed atoms
A version-independent evaluation of GV (2017), (1.1), p. 7. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

/-- At any atom of positive predictive mass, every version of the posterior
has the same event probabilities. No domination condition on the family. -/
theorem IsPosterior.apply_atom_eq {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSingletonClass X] {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    (hR : IsPosterior π K R) {x : X} (hx : (∫⁻ θ, K θ {x} ∂π) ≠ 0)
    {A : Set Θ} (ha : MeasurableSet A) :
    R x A = (∫⁻ θ in A, K θ {x} ∂π) / ∫⁻ θ, K θ {x} ∂π := by
  have hh := congrArg (fun m : Measure X => m {x}) (hR.restrict_prior_eq ha)
  rw [withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, Measure.bind_apply (measurableSet_singleton _) K.aemeasurable,
    Measure.bind_apply (measurableSet_singleton _) K.aemeasurable] at hh
  have hf : (∫⁻ θ, K θ {x} ∂π) ≠ ∞ := by
    rw [← Measure.bind_apply (measurableSet_singleton _) K.aemeasurable]
    exact measure_ne_top _ _
  rw [← hh, smul_eq_mul, mul_comm, ENNReal.mul_div_cancel_right hx hf]

/-- Integrated power likelihood on the unit interval, with a truncation at a.
This gives the numerator as well as the normalizer at a = 1. -/
theorem integral_power_likelihood_eq {X : Type*} [MeasurableSpace X]
    {K : Kernel ℝ X} {x : X} {n : ℕ}
    (hk : ∀ θ ∈ Icc (0 : ℝ) 1, K θ {x} = ENNReal.ofReal (θ ^ n))
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    (∫⁻ θ in Icc (0:ℝ) a, K θ {x} ∂volume) =
      ENNReal.ofReal (a ^ (n+1) / ((n:ℝ)+1)) := by
  have hi : IntegrableOn (fun x : ℝ => x ^ n) (Icc 0 a) volume :=
    (continuous_id.pow n).continuousOn.integrableOn_compact isCompact_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) a)] (fun x => x ^ n) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ using pow_nonneg hθ.1 n
  rw [setLIntegral_congr_fun (g := fun θ => ENNReal.ofReal (θ ^ n)) measurableSet_Icc
    (fun θ hθ => hk θ ⟨hθ.1, hθ.2.trans ha.2⟩),
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha.1, integral_pow]
  simp

/-- A uniform prior and likelihood θⁿ at the observed atom give a power CDF.
The observation space may include other outcomes of any type. -/
theorem IsPosterior.power_cdf_eq {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {K : Kernel ℝ X} [IsMarkovKernel K] {R : Kernel X ℝ} [IsMarkovKernel R]
    (hR : IsPosterior (volume.restrict (Icc (0:ℝ) 1)) K R)
    {x : X} {n : ℕ} (hk : ∀ θ ∈ Icc (0 : ℝ) 1, K θ {x} = ENNReal.ofReal (θ ^ n))
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    R x (Icc 0 a) = ENNReal.ofReal (a ^ (n+1)) := by
  have ht := integral_power_likelihood_eq hk (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have hpos : 0 < (n:ℝ)+1 := by positivity
  have hz : (∫⁻ θ in Icc (0:ℝ) 1, K θ {x} ∂volume) ≠ 0 := by
    rw [ht]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hR.apply_atom_eq hz measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc le_rfl ha.2), integral_power_likelihood_eq hk ha,
    ht, one_pow, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

end NonparametricBayes
