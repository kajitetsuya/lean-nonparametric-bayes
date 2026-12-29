/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.VariationalValue

/-! # The evidence lower bound for product proposals
GV (2017), §5.3, (5.8), pp. 109–111. The reference factors can
be arbitrary probability measures. Interactions, including latent
allocation probabilities, belong in the weight.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {Θ : Type*} [MeasurableSpace Θ]

theorem variationalValue_update (Q π F : Measure Θ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure F]
    {w : Θ → ℝ≥0∞} (hz : (∫⁻ θ, w θ ∂π) ∈ Ioo (0:ℝ≥0∞) ∞) :
    variationalValue Q (π.withDensity w) =
      if klDiv Q (weightedUpdate π w F) = ∞ then ⊥ else
        ↑(Real.log (∫⁻ θ, w θ ∂π).toReal - (klDiv Q (weightedUpdate π w F)).toReal) := by
  have he : (∫⁻ θ, w θ ∂π) • weightedUpdate π w F = π.withDensity w := by
    rw [weightedUpdate,ite_eq_left hz,smul_smul,ENNReal.mul_inv_cancel hz.1.ne' hz.2.ne,one_smul]
  simpa only [he] using variationalValue_smul Q (weightedUpdate π w F) hz

theorem variationalValue_density_eq {Q π : Measure Θ}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure π]
    (hq : FiniteKL Q π) {w : Θ → ℝ} (hw : Measurable w)
    (hp : ∀ᵐ θ ∂Q, 0 < w θ) (hi : Integrable (fun θ => Real.log (w θ)) Q)
    [IsFiniteMeasure (π.withDensity (fun θ => ENNReal.ofReal (w θ)))] :
    variationalValue Q (π.withDensity (fun θ => ENNReal.ofReal (w θ))) =
      ↑((∫ θ, Real.log (w θ) ∂Q) - (kl Q π).toReal) := by
  let U := π.withDensity (fun θ => ENNReal.ofReal (w θ))
  have ha := absolutelyContinuous_finiteKL hq
  have hb : Q ≪ U := absolutelyContinuous_withDensity_ofReal_of_positive_density ha hw hp
  have hu : U ≪ π := withDensity_absolutelyContinuous _ _
  have he : llr Q U =ᵐ[Q] fun θ => llr Q π θ - Real.log (w θ) := by
    filter_upwards [hb.ae_le (Measure.rnDeriv_eq_div ha hu),
      ha.ae_le (Measure.rnDeriv_withDensity π hw.ennreal_ofReal),Measure.rnDeriv_pos ha,
      ha.ae_le (Measure.rnDeriv_lt_top Q π),hp] with θ he hw' h1 h2 h3
    change U.rnDeriv π θ = _ at hw'
    simp only [llr_def]
    rw [he,hw',ENNReal.toReal_div,ENNReal.toReal_ofReal h3.le,
      Real.log_div (ENNReal.toReal_pos h1.ne' h2.ne).ne' h3.ne']
  have hm := finiteKL_integrable_llr hq
  have hU := (integrable_congr he).mpr (hm.sub hi)
  change variationalValue Q U = _
  rw [variationalValue,ite_eq_left (And.intro hb hU),integral_congr_ae he,integral_sub hm hi,
    neg_sub,kl_toReal_eq_integral_llr _ _ hq]

theorem variationalValue_meanField_eq {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {Q π : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (Q i)] [∀ i, IsProbabilityMeasure (π i)]
    (hq : ∀ i, FiniteKL (Q i) (π i))
    {w : (∀ i, X i) → ℝ} (hw : Measurable w)
    (hp : ∀ᵐ θ ∂Measure.pi Q, 0 < w θ)
    (hi : Integrable (fun θ => Real.log (w θ)) (Measure.pi Q))
    [IsFiniteMeasure ((Measure.pi π).withDensity (fun θ => ENNReal.ofReal (w θ)))] :
    variationalValue (Measure.pi Q)
      ((Measure.pi π).withDensity (fun θ => ENNReal.ofReal (w θ))) =
      ↑((∫ θ, Real.log (w θ) ∂Measure.pi Q) - ∑ i, (kl (Q i) (π i)).toReal) := by
  rw [variationalValue_density_eq (finiteKL_pi hq) hw hp hi,kl_eq_sum,
    ENNReal.toReal_sum (fun i _ => (hq i).ne)]

end NonparametricBayes
