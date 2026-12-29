/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.MultiscaleBridge
public import NonparametricBayes.PolyaTree.CodedSupremum

/-! # Multiscale fields of posterior laws
Castillo (2017), Theorem 3, pp. 2080–2081. Use the posterior
predictive measure as the center, so no choice of a density
version enters a Haar coefficient.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Real Topology
namespace NonparametricBayes

abbrev PathLaw := ProbabilityMeasure (ℕ → Bool)

def posteriorField (n : ℕ) (D : Measure PathLaw) (q : PathLaw) (l : List Bool) :=
  √(n:ℝ)*(haarMass (binaryMass (q : Measure _)) l -
    haarMass (binaryMass (sampleOnce (ℕ → Bool) ∘ₘ D)) l)

theorem measurable_posteriorField (n : ℕ) (D : Measure PathLaw) (l : List Bool) :
    Measurable (fun q => posteriorField n D q l) := by
  have hm (j) : Measurable (fun q : PathLaw => binaryMass (q : Measure _) j) :=
    ((sampleOnce (ℕ → Bool)).measurable_coe (measurableSet_binaryCell j)).ennreal_toReal
  exact measurable_const.mul ((measurable_const.mul ((hm _).sub (hm _))).sub measurable_const)

variable {a : ℕ → ℝ≥0} {n : ℕ} {P : Measure (ℕ → Bool)}
    {w : List Bool → ℝ} {δ : ℝ}

theorem measurePreserving_treeLawMap (a : ℕ → ℝ≥0) (y : TreeData n) :
    MeasurePreserving (treeLawMap Bool) (updatedTree (symmetricShapes a) n y)
      (treeLawPosterior a n y) :=
  ⟨measurable_treeLawMap,(Kernel.map_apply _ measurable_treeLawMap _).symm⟩

theorem bind_treeLawPosterior_eq_meanPosteriorLaw (a : ℕ → ℝ≥0) (y : TreeData n) :
    sampleOnce (ℕ → Bool) ∘ₘ treeLawPosterior a n y = meanPosteriorLaw a y := by
  ext S hS
  rw [← (measurePreserving_treeLawMap a y).map_eq,Measure.bind_apply hS (sampleOnce _).aemeasurable,
    lintegral_map ((sampleOnce _).measurable_coe hS) measurable_treeLawMap,
    meanPosteriorLaw_apply a y hS]
  rfl

theorem posteriorField_eq_posteriorHaar (a : ℕ → ℝ≥0) (y : TreeData n) (u : SplitArray) :
    posteriorField n (treeLawPosterior a n y) (treeLawMap Bool u) = posteriorHaar a y u := by
  funext l
  rw [posteriorField,bind_treeLawPosterior_eq_meanPosteriorLaw]
  rfl

def fieldSeparated (P : Measure (ℕ → Bool)) (w : List Bool → ℝ) (δ : ℝ)
    (n : ℕ) (D : Measure PathLaw) :=
  WeightedSeparated w δ D (posteriorField n D) (normalRows (List Bool)) (bridgeHaar P)

theorem fieldSeparated_tree_mem_multiscaleFailure {y : TreeData n} (hw : ∀ l, 0 < w l)
    (hy : ∀ᵐ u ∂updatedTree (symmetricShapes a) n y, WeightedNull w (posteriorHaar a y u))
    (h : fieldSeparated P w δ n (treeLawPosterior a n y)) :
    y ∈ multiscaleFailure P a w δ n := by
  obtain ⟨F,hF,he⟩ := h
  have ht := hF.integral_transfer hw (measurePreserving_treeLawMap a y)
    (measurable_posteriorField n (treeLawPosterior a n y)) (by
      simp_rw [posteriorField_eq_posteriorHaar]
      exact hy)
  simp_rw [posteriorField_eq_posteriorHaar] at ht
  rw [ht] at he
  exact ⟨F,hF,he⟩

end NonparametricBayes
