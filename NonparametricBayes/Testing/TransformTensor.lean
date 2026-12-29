/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.LawHull
public import NonparametricBayes.Testing.LocalizeHull

/-! # Hellinger transform over undominated rectangular families
GV (2017), Lemma D.6, p. 539. Neither the alternatives nor their
convex hulls are assumed dominated. The null and each alternative are
finite, and the suprema may be infinite.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {S : ∀ i, Set (Measure (X i))} {t : ℝ}

theorem ofReal_hellingerTransform_le_prod (P : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (P i)]
    (hf : ∀ i, ∀ Q ∈ S i, IsFiniteMeasure Q) (ht : t ∈ Ioo (0:ℝ) 1)
    {U : ι → ℝ≥0∞} (hu : ∀ i, ∀ Q ∈ convexHull ℝ≥0 (S i),
      ENNReal.ofReal (hellingerTransform (P i) Q t) ≤ U i)
    {Q : Measure (∀ i, X i)} (h : Q ∈ convexHull ℝ≥0 (tensorLaws S)) :
    ENNReal.ofReal (hellingerTransform (Measure.pi P) Q t) ≤ ∏ i, U i := by
  obtain ⟨μ,hμ,hp,hQ⟩ := exists_localize_tensor_hull P hf h
  let D := fun i => {R ∈ S i | R ≪ μ i}
  have hd (i) : D i ⊆ S i := fun _ hR => hR.1
  have hfin : ∀ i, ∀ R ∈ D i, IsFiniteMeasure R := fun i _ hR => hf i _ hR.1
  have hsf : ∀ i, ∀ R ∈ D i, SigmaFinite R := by
    intro i R hR
    have := hfin i R hR
    infer_instance
  have hac : ∀ i, ∀ R ∈ D i, R ≪ μ i := fun _ _ hR => hR.2
  have : IsFiniteMeasure Q := isFiniteMeasure_law_hull (isFiniteMeasure_tensorLaws hf) h
  have hq := absolutelyContinuous_law_hull (absolutelyContinuous_tensorLaws hfin hac) hQ
  obtain ⟨g,hg,he⟩ := hull_density_representative (μ := Measure.pi μ)
    (isFiniteMeasure_tensorLaws hfin) hQ
  rw [← powerIntegral_transform (absolutelyContinuous_pi_sigma hp) hq ht,
    powerIntegral_congr EventuallyEq.rfl he]
  refine tensor_hull_bound μ P hp hsf hac (sub_pos.mpr ht.2) ?_ hg
  intro i r hr
  have hfi : ∀ R ∈ convexHull ℝ≥0 (D i), IsFiniteMeasure R :=
    fun _ hR => isFiniteMeasure_law_hull (hfin i) hR
  have hm : r ∈ convexHull ℝ (riskDensity (μ i) '' convexHull ℝ≥0 (D i)) :=
    convexHull_mono (image_mono (subset_convexHull ℝ≥0 (D i))) hr
  obtain ⟨R,hR,hr'⟩ := exists_riskDensity_hull_of_convex hfi (convex_convexHull _ _) hm
  have := hfi R hR
  rw [powerIntegral_congr EventuallyEq.rfl hr',
    powerIntegral_transform (hp i) (absolutelyContinuous_law_hull (hac i) hR) ht]
  exact hu i R (convexHull_mono (hd i) hR)

def hullTransform {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    (T : Set (Measure Y)) (t : ℝ) : ℝ≥0∞ :=
  ⨆ Q ∈ convexHull ℝ≥0 T, ENNReal.ofReal (hellingerTransform P Q t)

theorem hullTransform_le_prod (P : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (P i)]
    (hf : ∀ i, ∀ Q ∈ S i, IsFiniteMeasure Q) (ht : t ∈ Ioo (0:ℝ) 1) :
    hullTransform (Measure.pi P) (tensorLaws S) t ≤ ∏ i, hullTransform (P i) (S i) t :=
  iSup₂_le fun _ hQ => ofReal_hellingerTransform_le_prod P hf ht
    (fun _ Q h => le_iSup₂_of_le Q h le_rfl) hQ

end NonparametricBayes
