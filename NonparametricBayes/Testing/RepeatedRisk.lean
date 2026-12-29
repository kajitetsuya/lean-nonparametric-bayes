/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.LawHull
public import NonparametricBayes.Testing.ProductMinimax

/-! # Joint weighted error for a repeated experiment
GV (2017), Corollary D.7, p. 539. The exponent uses any lower bound
on squared separation from the marginal convex hull. The null and
alternative errors are kept together, preserving the leading constant.
-/
@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {μ P Q : Measure X} {S : Set (Measure X)}

theorem isProbabilityMeasure_law_hull (hf : ∀ R ∈ S, IsProbabilityMeasure R)
    (h : Q ∈ convexHull ℝ≥0 S) : IsProbabilityMeasure Q := by
  suffices convexHull ℝ≥0 S ⊆ {R | IsProbabilityMeasure R} from this h
  apply convexHull_min (fun R hR => hf R hR)
  intro A hA B hB a b _ _ hab
  change IsProbabilityMeasure A at hA
  change IsProbabilityMeasure B at hB
  refine ⟨?_⟩
  rw [add_apply,smul_apply,smul_apply,measure_univ,measure_univ]
  simp [ENNReal.smul_def,← ENNReal.coe_add,hab]

theorem exists_repeated_weighted_risk [SigmaFinite μ] [IsProbabilityMeasure P]
    (n : ℕ) (hp : P ≪ μ) (hf : ∀ R ∈ S, IsProbabilityMeasure R)
    (hq : ∀ R ∈ S, R ≪ μ) {d : ℝ}
    (hd : ∀ R ∈ convexHull ℝ≥0 S, d ≤ (hellingerSq P R).toReal)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ φ : (Fin n → X) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0:ℝ) 1) ∧
      ∀ R ∈ S, a * (∫ x, φ x ∂Measure.pi fun _ : Fin n => P) +
        b * (∫ x, 1-φ x ∂Measure.pi fun _ : Fin n => R) ≤
          √(a*b) * exp (-(n*d)/2) := by
  let T := convexHull ℝ≥0 S
  have hT : ∀ R ∈ T, IsProbabilityMeasure R := fun _ hR => isProbabilityMeasure_law_hull hf hR
  have hi : ∀ R ∈ T, IsFiniteMeasure R := by
    intro R hR
    have := hT R hR
    infer_instance
  have hac : ∀ R ∈ T, R ≪ μ := fun _ hR => absolutelyContinuous_law_hull hq hR
  have h := rpow_mul_rpow_mem_attainableRisks (fun _ : Fin n => μ) (fun _ => P) (fun _ => hp)
    (S := fun _ => T) (fun _ => hi) (fun _ => hac) ha hb
    (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
    (U := fun _ => exp (-(d/2))) (fun _ => (exp_pos _).le)
    (fun _ g hg => by
      rw [show (1:ℝ)-1/2=1/2 by norm_num]
      exact convex_half_power_le hp (convex_convexHull _ _) hT hac hd hg)
  rw [show (1:ℝ)-1/2=1/2 by norm_num, ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul ha,← Real.exp_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,show (n:ℝ)*(-(d/2)) = -(n*d)/2 by ring] at h
  obtain ⟨φ,hm,hu,ht⟩ := h
  refine ⟨φ,hm,hu,fun R hR => ht _ ?_⟩
  exact ⟨fun _ => R,fun _ _ => subset_convexHull _ _ hR,rfl⟩

end NonparametricBayes
