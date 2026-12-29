/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.FiniteExperiment
public import NonparametricBayes.Contraction.Product
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Finite-coordinate boxes and independent product kernels
GV (2017), §9.5.4, Theorem 9.21, p. 257. The construction
allows an arbitrary index type and different coordinate spaces.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal
namespace NonparametricBayes
variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

def coordinateBoxes (X : ι → Type*) [∀ i, MeasurableSpace (X i)] :
    Set (Set (∀ i, X i)) :=
  {s | ∃ (I : Finset ι) (A : ∀ i, Set (X i)), (∀ i, MeasurableSet (A i)) ∧
    (∀ i ∉ I, A i = univ) ∧ univ.pi A = s}

theorem isPiSystem_coordinateBoxes : IsPiSystem (coordinateBoxes X) := by
  classical
  rintro _ ⟨I,A,hA,ha,rfl⟩ _ ⟨J,B,hB,hb,rfl⟩ _
  refine ⟨I ∪ J,fun i => A i ∩ B i,fun i => (hA i).inter (hB i),?_,?_⟩
  · intro i hi
    simp only [Finset.mem_union,not_or] at hi
    simp [ha i hi.1,hb i hi.2]
  ext x
  simp [forall_and]

theorem isCountablySpanning_coordinateBoxes : IsCountablySpanning (coordinateBoxes X) := by
  refine ⟨fun _ => univ,fun _ => ⟨∅,fun _ => univ,fun _ => .univ,fun _ _ => rfl,?_⟩,?_⟩
  · ext; simp
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_univ x⟩

omit [∀ i, MeasurableSpace (X i)] in
theorem box_restrict_eq {I : Finset ι} {A : ∀ i, Set (X i)}
    (ha : ∀ i ∉ I, A i = univ) : univ.pi A = Set.pi (↑I : Set ι) A := by
  ext x
  constructor
  · exact fun h i _ => h i (mem_univ i)
  intro h i _
  by_cases hi : i ∈ I
  · exact h i hi
  rw [ha i hi]
  exact mem_univ _

theorem generateFrom_coordinateBoxes_eq_pi :
    generateFrom (coordinateBoxes X) = MeasurableSpace.pi := by
  classical
  apply le_antisymm
  · refine generateFrom_le ?_
    rintro _ ⟨I,A,hA,ha,rfl⟩
    rw [box_restrict_eq ha]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hA i
  rw [pi_eq_generateFrom_projections]
  refine generateFrom_mono ?_
  rintro _ ⟨i,A,hA,rfl⟩
  let B : ∀ j, Set (X j) := Function.update (fun _ => univ) i A
  refine ⟨{i},B,?_,?_,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j;simpa [B] using hA
    simp [B,hj]
  · intro j hj
    simp only [Finset.mem_singleton] at hj
    simp [B,hj]
  · ext x
    constructor
    · intro h
      simpa [B] using h i (mem_univ i)
    intro h j _
    by_cases hj : j = i
    · subst j;simpa [B] using (show x i ∈ A from h)
    simp [B,hj]

variable {Ω : Type*} [MeasurableSpace Ω]

def independentKernel (K : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (K i)] :
    Kernel Ω (∀ i, X i) where
  toFun z := Measure.infinitePi (fun i => K i z)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    induction s,hs using MeasurableSpace.induction_on_inter
      generateFrom_coordinateBoxes_eq_pi.symm isPiSystem_coordinateBoxes with
    | empty => simp
    | basic s hs =>
      obtain ⟨I,A,hA,ha,rfl⟩ := hs
      simp_rw [box_restrict_eq ha,Measure.infinitePi_pi _ (fun i _ => hA i)]
      exact Finset.measurable_prod _ fun i _ => (K i).measurable_coe (hA i)
    | compl s hs ih =>
      simp_rw [measure_compl hs (measure_ne_top _ _),measure_univ]
      exact measurable_const.sub ih
    | iUnion s hdis hs ih =>
      simp_rw [measure_iUnion hdis hs]
      exact Measurable.tsum ih

instance isMarkovKernel_independentKernel (K : ∀ i, Kernel Ω (X i)) [∀ i, IsMarkovKernel (K i)] :
    IsMarkovKernel (independentKernel K) where
  isProbabilityMeasure z := by
    change IsProbabilityMeasure (Measure.infinitePi (fun i => K i z))
    infer_instance

/-- The product kernel that acts independently on each coordinate, by `K i` on coordinate `i`. -/
def coordinateKernel {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (K : ∀ i, Kernel (X i) (Y i)) [∀ i, IsMarkovKernel (K i)] :
    Kernel (∀ i, X i) (∀ i, Y i) :=
  independentKernel (fun i => (K i).comap (Function.eval i) (measurable_pi_apply i))

instance isMarkovKernel_coordinateKernel {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (K : ∀ i, Kernel (X i) (Y i)) [∀ i, IsMarkovKernel (K i)] :
    IsMarkovKernel (coordinateKernel K) := by unfold coordinateKernel;infer_instance

end NonparametricBayes
