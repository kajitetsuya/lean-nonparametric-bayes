/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.WeightedTranslation
public import NonparametricBayes.PolyaTree.CodedMultiscale
public import NonparametricBayes.PolyaTree.CenteringProbability

/-! # Recenter the posterior at the projected empirical measure
Castillo (2017), (11), p. 2080 and Theorem 3, p. 2081. The
projection retains the empirical mean at the cutoff itself.
The comparison concerns conditional integrals of test functions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology
namespace NonparametricBayes

variable {P : Measure (ℕ → Bool)} {a : ℕ → ℝ≥0} {n : ℕ} {w : List Bool → ℝ}

def projectedField (k : ℕ) (y : TreeData n) (q : PathLaw) (l : List Bool) :=
  √(n:ℝ)*(haarMass (binaryMass (q : Measure _)) l - projectedHaar k y l)

def projectedSeparated (P : Measure (ℕ → Bool)) (w : List Bool → ℝ) (δ : ℝ)
    (k : ℕ) (y : TreeData n) (D : Measure PathLaw) :=
  WeightedSeparated w δ D (projectedField k y) (normalRows (List Bool)) (bridgeHaar P)

theorem projectedField_eq (a : ℕ → ℝ≥0) (k : ℕ) (y : TreeData n) (q : PathLaw) :
    projectedField k y q =
      posteriorField n (treeLawPosterior a n y) q + centeringGap a k y := by
  funext l
  rw [Pi.add_apply,projectedField,posteriorField,bind_treeLawPosterior_eq_meanPosteriorLaw,
      centeringGap]
  ring

theorem posteriorField_support {y : TreeData n}
    (hy : ∀ᵐ u ∂updatedTree (symmetricShapes a) n y, WeightedNull w (posteriorHaar a y u)) :
    ∀ᵐ q ∂treeLawPosterior a n y, WeightedNull w (posteriorField n (treeLawPosterior a n y) q) := by
  refine weightedNull_transfer (measurePreserving_treeLawMap a y)
    (measurable_posteriorField n (treeLawPosterior a n y)) ?_
  simp_rw [posteriorField_eq_posteriorHaar]
  exact hy

theorem projectedSeparated_tree_mem_multiscaleFailure {y : TreeData n} {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hw : ∀ l, 0 < w l)
    (hy : ∀ᵐ u ∂updatedTree (symmetricShapes a) n y, WeightedNull w (posteriorHaar a y u))
    (hg : GoodCenter w (δ/2) (centeringGap a k y))
    (h : projectedSeparated P w δ k y (treeLawPosterior a n y)) :
    y ∈ multiscaleFailure P a w (δ/2) n :=
  fieldSeparated_tree_mem_multiscaleFailure hw hy (WeightedSeparated.translate hw
    (measurable_posteriorField n (treeLawPosterior a n y)) (posteriorField_support hy)
    hg.1 (projectedField_eq a k y) hδ hg.2 h)

variable [IsProbabilityMeasure P] {s : ℕ → ℝ} {b d c C A B : ℝ}

theorem ProcessRegular.tendsto_measure_sampleLaw_setOf_projectedSeparated
    (h : ProcessRegular P a b d c C)
    (hs : ShapeProfile a d A s)
    (hb : b ∈ Ioo (0:ℝ) 1) (hbd : b ≤ d) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 0 < B)
    {L : ℕ → ℕ} (hL : Tendsto L atTop atTop)
    (hk : ∀ᶠ n in atTop, ProfileCut d s B n (L n))
    (hw : ∀ l, 0 < w l) (hr : WeightedNull w haarEnvelope) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => sampleLaw P n
      {y | projectedSeparated P w δ (L n) y (treeLawPosterior a n y)}) atTop (𝓝 0) := by
  have ht := (h.tendsto_centering hs hb hbd hd hc hC hB hL hk hw hr (half_pos hδ)).add
    (h.tendsto_measure_sampleLaw_multiscaleFailure hb hd hc hC hw hr (half_pos hδ))
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht (.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [(h.support_laws hb hd hc hC hw hr hn).1] with y hy he
  by_cases hg : GoodCenter w (δ/2) (centeringGap a (L n) y)
  · exact Or.inr (projectedSeparated_tree_mem_multiscaleFailure hδ hw hy hg he)
  exact Or.inl hg

end NonparametricBayes
