/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.ConvexLaws
public import NonparametricBayes.Divergence.HellingerTransform

/-! # Comparing convex hulls of densities and laws
GV (2017), Lemma D.6, p. 539. Use nonnegative scalars on measures
and real scalars on functions. Neither normalization nor a canonical
choice of versions is needed.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ P Q : Measure X} {S : Set (Measure X)}

theorem isFiniteMeasure_law_hull (hf : ∀ R ∈ S, IsFiniteMeasure R)
    (h : Q ∈ convexHull ℝ≥0 S) : IsFiniteMeasure Q := by
  suffices convexHull ℝ≥0 S ⊆ {R | IsFiniteMeasure R} from this h
  apply convexHull_min (fun R hR => hf R hR)
  intro A hA B hB a b _ _ _
  change IsFiniteMeasure A at hA
  change IsFiniteMeasure B at hB
  change IsFiniteMeasure (a • A + b • B)
  infer_instance

theorem absolutelyContinuous_law_hull (hq : ∀ R ∈ S, R ≪ μ) (h : Q ∈ convexHull ℝ≥0 S) : Q ≪ μ := by
  suffices convexHull ℝ≥0 S ⊆ {R | R ≪ μ} from this h
  apply convexHull_min (fun R hR => hq R hR)
  intro A hA B hB a b _ _ _
  exact (Measure.AbsolutelyContinuous.smul_left (show A ≪ μ from hA) a).add_left
    (Measure.AbsolutelyContinuous.smul_left (show B ≪ μ from hB) b)

variable [SigmaFinite μ]

theorem hull_density_representative (hf : ∀ R ∈ S, IsFiniteMeasure R)
    (h : Q ∈ convexHull ℝ≥0 S) :
    ∃ g ∈ convexHull ℝ (riskDensity μ '' S), riskDensity μ Q =ᵐ[μ] g := by
  let T := convexHull ℝ (riskDensity μ '' S)
  let D := {R : Measure X | IsFiniteMeasure R ∧ ∃ g ∈ T, riskDensity μ R =ᵐ[μ] g}
  suffices convexHull ℝ≥0 S ⊆ D from (this h).2
  apply convexHull_min
  · intro R hR
    exact ⟨hf R hR,_,subset_convexHull ℝ _ ⟨R,hR,rfl⟩,EventuallyEq.rfl⟩
  rintro A ⟨hA,g,hg,he⟩ B ⟨hB,k,hk,hh⟩ a b _ _ hab
  have hs : (a:ℝ) + (b:ℝ) = 1 := by exact_mod_cast hab
  refine ⟨inferInstance,_,(convex_convexHull ℝ _) hg hk a.coe_nonneg b.coe_nonneg hs,?_⟩
  refine (riskDensity_ae_eq_riskDensity A B μ a b).trans ?_
  filter_upwards [he,hh] with x hx hy
  simp only [Pi.add_apply,Pi.smul_apply,hx,hy]

omit [SigmaFinite μ] in
theorem powerIntegral_congr {p p' q q' : X → ℝ} (hp : p =ᵐ[μ] p')
    (hq : q =ᵐ[μ] q') (a b : ℝ) : powerIntegral μ p q a b = powerIntegral μ p' q' a b := by
  apply lintegral_congr_ae
  filter_upwards [hp,hq] with x hx hy
  simp only [hx,hy]

theorem powerIntegral_transform [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hp : P ≪ μ) (hq : Q ≪ μ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    powerIntegral μ (riskDensity μ P) (riskDensity μ Q) t (1-t) =
      ENNReal.ofReal (hellingerTransform P Q t) := by
  rw [hellingerTransform_eq_integral_transformDensity hp hq,ofReal_integral_eq_lintegral_ofReal
    (integrable_transformDensity P Q μ (Ioo_subset_Icc_self ht))
    (.of_forall fun _ => geometricKernel_nonneg _ _ _)]
  refine lintegral_congr fun x => ?_
  simp only [transformDensity,riskDensity,
    geometricKernel_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht,
    ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg t)]

end NonparametricBayes
