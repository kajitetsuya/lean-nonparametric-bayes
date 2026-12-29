/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.TensorHull

/-! # Localizing a convex hull to dominated subfamilies
GV (2017), Lemma D.6, p. 539. A mixture in a convex hull involves
only finitely many alternatives, even if no reference dominates the
entire family. The proof combines the references under binary mixing.
-/
@[expose] public section
open MeasureTheory Set
open scoped NNReal
namespace NonparametricBayes
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {S T : ∀ i, Set (Measure (X i))}

theorem tensorLaws_mono (h : ∀ i, S i ⊆ T i) : tensorLaws S ⊆ tensorLaws T := by
  rintro _ ⟨Q,hQ,rfl⟩
  exact ⟨Q,fun i hi => h i (hQ i hi),rfl⟩

theorem isFiniteMeasure_tensorLaws (h : ∀ i, ∀ Q ∈ S i, IsFiniteMeasure Q) :
    ∀ Q ∈ tensorLaws S, IsFiniteMeasure Q := by
  rintro _ ⟨Q,hQ,rfl⟩
  have : ∀ i, IsFiniteMeasure (Q i) := fun i => h i _ (hQ i (mem_univ i))
  infer_instance

theorem absolutelyContinuous_tensorLaws {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    (hf : ∀ i, ∀ Q ∈ S i, IsFiniteMeasure Q) (h : ∀ i, ∀ Q ∈ S i, Q ≪ μ i) :
    ∀ Q ∈ tensorLaws S, Q ≪ Measure.pi μ := by
  rintro _ ⟨Q,hQ,rfl⟩
  have : ∀ i, IsFiniteMeasure (Q i) := fun i => hf i _ (hQ i (mem_univ i))
  exact absolutelyContinuous_pi_sigma fun i => h i _ (hQ i (mem_univ i))

theorem exists_localize_tensor_hull (P : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (P i)]
    (hf : ∀ i, ∀ Q ∈ S i, IsFiniteMeasure Q)
    {Q : Measure (∀ i, X i)} (h : Q ∈ convexHull ℝ≥0 (tensorLaws S)) :
    ∃ μ : ∀ i, Measure (X i), (∀ i, IsFiniteMeasure (μ i)) ∧ (∀ i, P i ≪ μ i) ∧
      Q ∈ convexHull ℝ≥0 (tensorLaws fun i => {R ∈ S i | R ≪ μ i}) := by
  let D := fun (μ : ∀ i, Measure (X i)) i => {R ∈ S i | R ≪ μ i}
  let C := {R | ∃ μ : ∀ i, Measure (X i), (∀ i, IsFiniteMeasure (μ i)) ∧
    (∀ i, P i ≪ μ i) ∧ R ∈ convexHull ℝ≥0 (tensorLaws (D μ))}
  suffices convexHull ℝ≥0 (tensorLaws S) ⊆ C from this h
  apply convexHull_min
  · rintro _ ⟨R,hR,rfl⟩
    have : ∀ i, IsFiniteMeasure (R i) := fun i => hf i _ (hR i (mem_univ i))
    refine ⟨fun i => P i + R i,fun i => inferInstance,
      fun i => Measure.AbsolutelyContinuous.rfl.add_right _, subset_convexHull _ _ ?_⟩
    exact ⟨R,fun i hi => ⟨hR i hi,Measure.AbsolutelyContinuous.rfl.add_right' _⟩,rfl⟩
  rintro A ⟨μ,hμ,hp,hA⟩ B ⟨ν,hν,_,hB⟩ a b ha hb he
  let ρ := fun i => μ i + ν i
  have h1 : tensorLaws (D μ) ⊆ tensorLaws (D ρ) :=
    tensorLaws_mono (fun i _ hR => ⟨hR.1,hR.2.add_right _⟩)
  have h2 : tensorLaws (D ν) ⊆ tensorLaws (D ρ) :=
    tensorLaws_mono (fun i _ hR => ⟨hR.1,hR.2.add_right' _⟩)
  refine ⟨ρ,fun i => by unfold ρ; infer_instance,fun i => (hp i).add_right _,?_⟩
  exact (convex_convexHull ℝ≥0 _) (convexHull_mono h1 hA) (convexHull_mono h2 hB) ha hb he

end NonparametricBayes
