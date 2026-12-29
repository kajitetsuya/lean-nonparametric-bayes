/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletBeta
public import NonparametricBayes.Dirichlet.Sethuraman

/-! # The independent gamma ratio has Mathlib's beta law
GV (2017), Proposition G.2, p. 563 and Theorem 4.12, p. 72.
The second component is the numerator, hence the reversed order of shapes.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace NonparametricBayes

def gammaShare (z : ℝ × ℝ) := z.2 / (z.1 + z.2)

theorem measurable_gammaShare : Measurable gammaShare := by
  unfold gammaShare
  fun_prop

theorem map_gammaShare_eq_betaMeasure {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    ((gammaCell a).prod (gammaCell b)).map gammaShare = betaMeasure b a := by
  let s : Fin 2 → ℝ≥0 := ![a,b]
  have hs : ∑ i, s i = s 1 + a := by simp [Fin.sum_univ_two, s, add_comm]
  have he : (Measure.pi fun i => gammaCell (s i)).map
      (MeasurableEquiv.piFinTwo (fun _ => ℝ)) = (gammaCell a).prod (gammaCell b) :=
    (measurePreserving_piFinTwo (α := fun _ => ℝ) (fun i => gammaCell (s i))).map_eq
  have hl := map_dirichletLaw_eq_betaMeasure s 1 hb ha hs
  rw [dirichletLaw, Measure.map_map (measurable_pi_apply 1) measurable_proportions] at hl
  rw [← he, Measure.map_map measurable_gammaShare (MeasurableEquiv.piFinTwo _).measurable]
  refine Eq.trans (congrArg (fun l => (Measure.pi fun i => gammaCell (s i)).map l) ?_) hl
  funext y
  change y 1 / (y 0 + y 1) = y 1 / ∑ i, y i
  rw [Fin.sum_univ_two]

variable {X : Type*} [MeasurableSpace X] {H : Measure X} [IsProbabilityMeasure H]

/-- Independence of the break and the new location as a joint law identity. -/
theorem map_gammaBreak_eq_prod_betaMeasure {m b : ℝ≥0} (hm : 0 < m) (hb : 0 < b) :
    (gammaInnovation H m b).map (fun z => (gammaBreak z,z.2.2)) =
      (betaMeasure b m).prod H := by
  have hf : Measurable (fun z : ℝ × ℝ × X => (gammaBreak z,z.2.2)) :=
    measurable_gammaBreak.prodMk measurable_snd.snd
  rw [gammaInnovation, ← Measure.prodAssoc_prod, Measure.map_map hf MeasurableEquiv.prodAssoc.measurable]
  change (((gammaCell m).prod (gammaCell b)).prod H).map (Prod.map gammaShare id) = _
  rw [← Measure.map_prod_map _ _ measurable_gammaShare measurable_id, Measure.map_id,
    map_gammaShare_eq_betaMeasure hm hb]

end NonparametricBayes
