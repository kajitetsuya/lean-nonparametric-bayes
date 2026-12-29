/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.MinimaxDensity
public import NonparametricBayes.Testing.OverlapTransform
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Dominated minimax testing
GV (2017), (D.1)–(D.3) and Proposition D.1, pp. 533–534. Use the least
uniform bound to express attainment even when a particular test has
unbounded risk over the alternative. The null may have any finite mass.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ P Q : Measure X}
    {S : Set (Measure X)} {a b t : ℝ}

def attainableRisks (P : Measure X) (S : Set (Measure X)) (a b : ℝ) : Set ℝ :=
  {u | ∃ φ : X → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0:ℝ) 1) ∧
    ∀ Q ∈ S, a * (∫ x, φ x ∂P) + b * (∫ x, 1 - φ x ∂Q) ≤ u}

def riskDensity (μ P : Measure X) (x : X) := (P.rnDeriv μ x).toReal

theorem risk_change_measure_eq [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite μ]
    (hp : P ≪ μ) (hq : Q ≪ μ) (φ : X → ℝ) (a b : ℝ) :
    densityRisk μ (riskDensity μ P) (riskDensity μ Q) φ a b =
      a * (∫ x, φ x ∂P) + b * (∫ x, 1 - φ x ∂Q) := by
  unfold densityRisk riskDensity
  simp_rw [mul_comm (φ _) (P.rnDeriv μ _).toReal,
    mul_comm (1-φ _) (Q.rnDeriv μ _).toReal]
  rw [integral_toReal_rnDeriv_mul hp,integral_toReal_rnDeriv_mul hq]

theorem risk_image_integrable [SigmaFinite μ]
    (hf : ∀ Q ∈ S, IsFiniteMeasure Q) :
    ∀ q ∈ riskDensity μ '' S, Integrable q μ := by
  rintro _ ⟨Q,hQ,rfl⟩
  let := hf Q hQ
  exact Measure.integrable_toReal_rnDeriv

theorem risk_image_nonneg (μ : Measure X) (S : Set (Measure X)) :
    ∀ q ∈ riskDensity μ '' S, ∀ᵐ x ∂μ, 0 ≤ q x := by
  rintro _ ⟨Q,_,rfl⟩
  exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg

theorem attainableRisks_eq [IsFiniteMeasure P] [SigmaFinite μ]
    (hp : P ≪ μ) (hf : ∀ Q ∈ S, IsFiniteMeasure Q) (hq : ∀ Q ∈ S, Q ≪ μ) (a b : ℝ) :
    attainableRisks P S a b =
      {u | ∃ φ : X → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0:ℝ) 1) ∧
        ∀ q ∈ riskDensity μ '' S, densityRisk μ (riskDensity μ P) q φ a b ≤ u} := by
  ext u
  constructor
  · rintro ⟨φ,hm,hu,he⟩
    refine ⟨φ,hm,hu,?_⟩
    rintro _ ⟨Q,hQ,rfl⟩
    let := hf Q hQ
    rw [risk_change_measure_eq hp (hq Q hQ)]
    exact he Q hQ
  rintro ⟨φ,hm,hu,he⟩
  refine ⟨φ,hm,hu,?_⟩
  intro Q hQ
  let := hf Q hQ
  rw [← risk_change_measure_eq hp (hq Q hQ)]
  exact he _ ⟨Q,hQ,rfl⟩

/-- A finite reference with bounded null density always exists. -/
theorem exists_testing_reference [IsFiniteMeasure P] [SFinite μ] (hp : P ≪ μ)
    (hq : ∀ Q ∈ S, Q ≪ μ) :
    ∃ R : Measure X, IsFiniteMeasure R ∧ P ≤ R ∧ R ≪ μ ∧ ∀ Q ∈ S, Q ≪ R := by
  obtain ⟨ν,hν,hm,hn⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  exact ⟨P+ν,inferInstance,(fun s => by rw [add_apply]; exact le_self_add), hp.add_left hn,
    fun Q hQ => ((hq Q hQ).trans hm).add_right' P⟩

/-- The right side is the supremum of the weighted overlaps. Use
densityOverlap_L1_eq to expand each overlap as half the sum of weighted
masses minus half the L¹ distance. -/
theorem dominated_minimax [IsFiniteMeasure P] [SFinite μ] (hp : P ≪ μ)
    (hf : ∀ Q ∈ S, IsFiniteMeasure Q) (hq : ∀ Q ∈ S, Q ≪ μ) (hs : S.Nonempty)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ R : Measure X, IsFiniteMeasure R ∧ P ≤ R ∧ R ≪ μ ∧ (∀ Q ∈ S, Q ≪ R) ∧
      IsLeast (attainableRisks P S a b)
        (sSup ((fun q => densityOverlap R (riskDensity R P) q a b) ''
          convexHull ℝ (riskDensity R '' S))) := by
  obtain ⟨R,hR,hpR,hRm,hqR⟩ := exists_testing_reference hp hq
  refine ⟨R,hR,hpR,hRm,hqR,?_⟩
  rw [attainableRisks_eq (Measure.absolutelyContinuous_of_le hpR) hf hqR]
  have hu : ∀ᵐ x ∂R, riskDensity R P x ≤ 1 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hpR] with x hx
    simpa [riskDensity] using ENNReal.toReal_mono ENNReal.one_ne_top hx
  exact isLeast_setOf_exists_and_measurable Measure.integrable_toReal_rnDeriv hu
      (risk_image_integrable hf)
    (risk_image_nonneg R S) (hs.image _) ha hb

end NonparametricBayes
