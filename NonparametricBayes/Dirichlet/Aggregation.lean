/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaSum

/-!
# Grouping finite Dirichlet cells
GV (2017), Proposition G.3, p. 563. A map on finite indices can have
empty fibers. A group containing only null cells has zero shape.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Sum the entries in each fiber, without ordering the source or target. -/
def groupMass {A : Type*} [AddCommMonoid A] (f : I → J) (x : I → A) (j : J) : A :=
  ∑ i : {i // f i = j}, x i.val

theorem sum_groupMass {A : Type*} [AddCommMonoid A] (f : I → J) (x : I → A) :
    ∑ j, groupMass f x j = ∑ i, x i := by
  have he := (Equiv.sigmaFiberEquiv f).sum_comp x
  rw [Fintype.sum_sigma] at he
  exact he

omit [Fintype J] in
theorem measurable_groupMass (f : I → J) : Measurable (groupMass (A := ℝ) f) := by
  apply Measurable.of_eval
  intro j
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i.val

theorem groupMass_eq_proportions (f : I → J) (x : I → ℝ) :
    groupMass f (proportions x) = proportions (groupMass f x) := by
  funext j
  rw [proportions, sum_groupMass]
  unfold groupMass proportions
  rw [Finset.sum_div]

/-- Rearranging the independent coordinates by fibers produces independent
blocks. The fiber types are allowed to depend on the block. -/
theorem map_fibers (f : I → J) {X : Type*} [MeasurableSpace X]
    (P : I → Measure X) [∀ i, IsProbabilityMeasure (P i)] :
    (Measure.pi P).map (fun x j (i : {i // f i = j}) => x i.val) =
      Measure.pi (fun j => Measure.pi (fun i : {i // f i = j} => P i.val)) := by
  let F := fun j => {i // f i = j}
  let e := Equiv.sigmaFiberEquiv f
  let E := MeasurableEquiv.piCongrLeft (fun _ : I => X) e
  let C := MeasurableEquiv.piCurry (fun j (_ : F j) => X)
  have hE : (Measure.pi P).map E.symm = Measure.pi (fun i => P (e i)) := by
    symm
    exact E.map_apply_eq_iff_map_symm_apply_eq.mp
      (measurePreserving_piCongrLeft (α := fun _ => X) P e).map_eq
  have hC : (Measure.pi (fun i => P (e i))).map C =
      Measure.pi (fun j => Measure.pi (fun i : F j => P i.val)) := by
    have he := Measure.infinitePi_map_piCurry (fun j (i : {i // f i = j}) => P i.val)
    simp only [Measure.infinitePi_eq_pi] at he
    exact he
  have hh : (fun (x : I → X) j (i : {i // f i = j}) => x i.val) = C ∘ E.symm := by
    funext x j i
    exact (Equiv.piCongrLeft_symm_apply (fun _ : I => X) e x ⟨j,i⟩).symm
  rw [hh, ← Measure.map_map C.measurable E.symm.measurable, hE, hC]

/-- Grouped gamma weights are again mutually independent with aggregated shapes. -/
theorem map_groupMass_eq_pi_gammaCell (f : I → J) (a : I → ℝ≥0) :
    (Measure.pi fun i => gammaCell (a i)).map (groupMass (A := ℝ) f) =
      Measure.pi (fun j => gammaCell (groupMass f a j)) := by
  let w := fun (x : I → ℝ) j (i : {i // f i = j}) => x i.val
  let g := fun j (y : {i // f i = j} → ℝ) => ∑ i, y i
  have hw : Measurable w := by unfold w; fun_prop
  have hg : Measurable (fun (x : ∀ j, {i // f i = j} → ℝ) j => g j (x j)) := by unfold g; fun_prop
  have hm : ∀ j, Measurable (g j) := by intro j; unfold g; fun_prop
  have he : groupMass (A := ℝ) f = (fun (x : ∀ j, {i // f i = j} → ℝ) j => g j (x j)) ∘ w := rfl
  rw [he, ← Measure.map_map hg hw]
  unfold w
  rw [map_fibers]
  let P := fun j => Measure.pi (fun i : {i // f i = j} => gammaCell (a i.val))
  have eq (j) : (P j).map (g j) = gammaCell (groupMass f a j) :=
    map_sum_eq_gammaCell (fun i : {i // f i = j} => a i.val)
  have hfin (j) : SigmaFinite ((P j).map (g j)) := by rw [eq]; infer_instance
  rw [Measure.pi_map_pi (μ := P) (f := g) (fun j => (hm j).aemeasurable)]
  exact congrArg Measure.pi (funext eq)

/-- Dirichlet aggregation by arbitrary finite grouping, with zeros preserved.
The positive-total premise is needed for simplex support, not this identity. -/
theorem dirichletLaw_groupMass (f : I → J) (a : I → ℝ≥0) :
    (dirichletLaw a).map (groupMass (A := ℝ) f) = dirichletLaw (groupMass f a) := by
  unfold dirichletLaw
  rw [Measure.map_map (measurable_groupMass _) measurable_proportions,
    ← map_groupMass_eq_pi_gammaCell,
      Measure.map_map measurable_proportions (measurable_groupMass _)]
  exact congrArg (fun g => (Measure.pi fun i => gammaCell (a i)).map g)
    (show groupMass f ∘ proportions =
      proportions ∘ groupMass f from funext (groupMass_eq_proportions f))

end NonparametricBayes
