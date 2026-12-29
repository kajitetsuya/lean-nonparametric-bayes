/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.MeanSplitFlow

/-! # Concentration of the sample-dependent split center
Castillo (2017), Theorems 2–3, pp. 2079–2081.
The conditional split mean and the draw are controlled
around the same center, using the same deterministic scale.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {n : ℕ} {a : ℕ → ℝ≥0}

theorem measurable_visits (n : ℕ) (l : List Bool) :
    Measurable (fun y : TreeData n => visits y l) :=
  Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_const.indicator (measurableSet_binaryCell l)).comp (measurable_pi_apply i)

theorem measurable_posteriorSplit (a : ℕ → ℝ≥0) (n : ℕ) (l : List Bool) :
    Measurable (fun y : TreeData n => posteriorSplit a y l) :=
  (measurable_const.add (measurable_visits _ _)).div (measurable_const.add (measurable_visits _ _))

theorem split_center_deviation_le (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (n : ℕ) (ha : ∀ j, 0 < a j) (l : List Bool) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    (sampleLaw P n).real {y | 2*t < |posteriorSplit a y l-shrinkSplit a n P l|} ≤
      8*exp (-(expectedShape a n P l*t^2)/256) := by
  let g := fun y : TreeData n => posteriorSplit a y l
  have hm : Measurable g := measurable_posteriorSplit _ _ _
  have hp : 0 < (a l.length:ℝ) := by exact_mod_cast ha _
  have hs : binaryCell (false::l) ⊆ binaryCell l := by
    rw [binaryCell_cons]
    exact inter_subset_left
  have h := split_ratio_tail_le (P := P) (n := n) (measurableSet_binaryCell l)
    (measurableSet_binaryCell _) hs (Kernel.deterministic g hm)
    (f := id) measurable_id (a := (a l.length:ℝ)) (b := 2*(a l.length:ℝ))
    (A := expectedShape a n P l) rfl (by positivity) ⟨hp.le,by linarith⟩ ht hu
  have he (y : TreeData n) :
      ((Kernel.deterministic g hm) y).real {z | t < |z-g y|} = 0 := by
    rw [Kernel.deterministic_apply,measureReal_def,
      Measure.dirac_apply' _ (measurableSet_lt measurable_const (by fun_prop))]
    simp [not_lt.mpr ht.le]
  have hh := h (fun y => (he y).le.trans (by positivity))
  rw [Measure.deterministic_comp_eq_map hm,measureReal_def,Measure.map_apply hm
    (measurableSet_lt measurable_const (by fun_prop))] at hh
  exact hh

end NonparametricBayes
