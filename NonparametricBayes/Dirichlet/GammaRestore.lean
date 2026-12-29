/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaTilt
public import NonparametricBayes.Dirichlet.Aggregation

/-! # Recovering independent gamma weights
Converse direction of the gamma representation in GV (2017), Appendix G,
p. 563. Zero components and even a zero total are allowed in this identity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {I : Type*} [Fintype I]

/-- Restore the radial component of a vector of proportions. -/
def restoreMass (z : (I → ℝ) × ℝ) (i : I) : ℝ := z.1 i * z.2

omit [Fintype I] in
theorem measurable_restoreMass : Measurable (restoreMass (I := I)) := by
  unfold restoreMass
  fun_prop

/-- An independent gamma total restores mutually independent components. -/
theorem map_restoreMass_eq_pi_gammaCell (a : I → ℝ≥0) :
    ((dirichletLaw a).prod (gammaCell (∑ i, a i))).map restoreMass =
      Measure.pi (fun i => gammaCell (a i)) := by
  let P := fun i => gammaCell (a i)
  let s := fun y : I → ℝ => ∑ i, y i
  have hs : Measurable s := by unfold s; fun_prop
  have he := (indepFun_proportions a).map_prod_eq_prod_map_map
    measurable_proportions.aemeasurable hs.aemeasurable
  rw [dirichletLaw, ← map_sum_eq_gammaCell, ← he,
    Measure.map_map measurable_restoreMass (measurable_proportions.prodMk hs)]
  have h : ∀ᵐ y ∂Measure.pi P, ∀ i, 0 ≤ y i ∧ (0 < y i ↔ 0 < a i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval P i).ae (gammaCell_support _)
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [h] with y hy
  funext i
  change y i / (∑ k, y k) * (∑ k, y k) = y i
  by_cases hz : ∑ k, y k = 0
  · have hi := Finset.single_le_sum (f := y) (fun k _ => (hy k).1) (Finset.mem_univ i)
    rw [hz] at hi
    rw [le_antisymm hi (hy i).1, zero_div, zero_mul]
  exact div_mul_cancel₀ _ hz

/-- Merge an extra atom into cell j. -/
def insertMass [DecidableEq I] {A : Type*} [AddCommMonoid A] (j : I)
    (z : (I → A) × A) (i : I) : A := z.1 i + if i = j then z.2 else 0

theorem groupMass_eq_insertMass [DecidableEq I] {A : Type*} [AddCommMonoid A] (j : I)
    (y : Option I → A) :
    groupMass (fun i => i.getD j) y = insertMass j (fun i => y (some i), y none) := by
  funext i
  unfold groupMass
  rw [← Finset.sum_subtype (Finset.univ.filter (fun k : Option I => k.getD j = i))
    (fun k => by simp) y, Finset.sum_filter, Fintype.sum_option]
  simp [insertMass, eq_comm, add_comm]

omit [Fintype I] in
theorem measurable_insertMass [DecidableEq I] (j : I) :
    Measurable (insertMass (A := ℝ) j) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i = j <;> simp only [insertMass, hi, ite_true, ite_false] <;> fun_prop

/-- Independent gamma increments add to the shape of just the designated cell. -/
theorem gammaCell_insertMass [DecidableEq I] (a : I → ℝ≥0) (j : I) (b : ℝ≥0) :
    ((Measure.pi fun i => gammaCell (a i)).prod (gammaCell b)).map (insertMass j) =
      Measure.pi (fun i => gammaCell (insertMass j (a,b) i)) := by
  let c : Option I → ℝ≥0 := fun i => Option.elim i b a
  let f := fun i : Option I => i.getD j
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option I => ℝ)).symm
  have he : ((Measure.pi fun i => gammaCell (a i)).prod (gammaCell b)).map e =
      Measure.pi (fun i => gammaCell (c i)) :=
    Measure.pi_map_piOptionEquivProd (β := fun _ : Option I => ℝ) (fun i => gammaCell (c i))
  have ha : groupMass f c = insertMass j (a,b) := groupMass_eq_insertMass j c
  have hg : groupMass (A := ℝ) f ∘ e = insertMass j :=
    funext fun z => groupMass_eq_insertMass j (e z)
  rw [← ha, ← map_groupMass_eq_pi_gammaCell, ← he,
      Measure.map_map (measurable_groupMass f) e.measurable, hg]

end NonparametricBayes
