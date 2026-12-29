/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaRestore

/-! # Refining the gamma representation after a single increment
GV (2017), Proposition G.2, p. 563 and Theorem 4.6, p. 62.
The added mass has arbitrary nonnegative shape.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace NonparametricBayes
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Restore a total, add to one cell, and normalize again. -/
def reinforceVector (j : I) (z : ((I → ℝ) × ℝ) × ℝ) : I → ℝ :=
  proportions (insertMass j (restoreMass z.1, z.2))

theorem measurable_reinforceVector (j : I) : Measurable (reinforceVector j) :=
  measurable_proportions.comp ((measurable_insertMass j).comp
    ((measurable_restoreMass.comp measurable_fst).prodMk measurable_snd))

theorem map_reinforceVector_eq_dirichletLaw (a : I → ℝ≥0) (j : I) (b : ℝ≥0) :
    (((dirichletLaw a).prod (gammaCell (∑ i, a i))).prod (gammaCell b)).map
      (reinforceVector j) = dirichletLaw (insertMass j (a,b)) := by
  let P := (dirichletLaw a).prod (gammaCell (∑ i, a i))
  have he : (P.prod (gammaCell b)).map (Prod.map restoreMass id) =
      (Measure.pi fun i => gammaCell (a i)).prod (gammaCell b) := by
    rw [← Measure.map_prod_map P (gammaCell b) measurable_restoreMass measurable_id,
      Measure.map_id, show P.map restoreMass = _ from map_restoreMass_eq_pi_gammaCell a]
  conv_rhs => rw [dirichletLaw, ← gammaCell_insertMass, ← he]
  rw [
    Measure.map_map (measurable_insertMass j) (measurable_restoreMass.prodMap measurable_id),
    Measure.map_map measurable_proportions ((measurable_insertMass j).comp
      (measurable_restoreMass.prodMap measurable_id))]
  rfl

theorem reinforceVector_apply (j : I) (w : I → ℝ) (hw : ∑ i, w i = 1)
    (t u : ℝ) (i : I) :
    reinforceVector j ((w,t),u) i = t / (t+u) * w i + if i = j then u / (t+u) else 0 := by
  have he : ∑ k, insertMass j (restoreMass (w,t), u) k = t + u := by
    simp [insertMass, restoreMass, Finset.sum_add_distrib, ← Finset.sum_mul, hw]
  rw [reinforceVector, proportions, he]
  by_cases h : i = j <;> simp [insertMass, restoreMass, h, add_div] <;> ring

end NonparametricBayes
