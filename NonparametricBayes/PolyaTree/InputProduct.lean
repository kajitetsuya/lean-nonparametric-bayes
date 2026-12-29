/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BridgeFlow
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Realizing a joint sample and posterior from an independent source
Castillo (2017), Theorem 3, pp. 2080–2081. The transport identity
uses the whole conditional array law for each observation vector.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace NonparametricBayes

theorem measurePreserving_prod {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] {P : Measure X} {Q : Measure Y} [SFinite Q]
    {ν : Measure U} [SFinite ν] {κ : Kernel Y V} [IsSFiniteKernel κ]
    {f : X → Y} {g : Y → U → V} (hf : MeasurePreserving f P Q)
    (hg : Measurable (Function.uncurry g)) (he : ∀ y, ν.map (g y) = κ y) :
    MeasurePreserving (fun z : X × U => (f z.1,g (f z.1) z.2)) (P.prod ν) (Q ⊗ₘ κ) := by
  have hm : Measurable (fun z : X × U => (f z.1,g (f z.1) z.2)) :=
    (hf.measurable.comp measurable_fst).prodMk
      (hg.comp ((hf.measurable.comp measurable_fst).prodMk measurable_snd))
  refine ⟨hm,?_⟩
  ext S hs
  rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs),Measure.compProd_apply hs,
    ← hf.lintegral_comp (Kernel.measurable_kernel_prodMk_left (κ := κ) hs)]
  refine lintegral_congr fun x => ?_
  rw [← he,Measure.map_apply (show Measurable (g (f x)) from hg.comp measurable_prodMk_left)
    (measurable_prodMk_left hs)]
  rfl

abbrev TreeInput := (ℕ → ℕ → Bool) × SplitInput

def treeInputLaw (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] (a : ℕ → ℝ≥0) :=
  (Measure.infinitePi (fun _ : ℕ => P)).prod (splitInputLaw a)

attribute [local instance] isProbabilityMeasure_splitInputLaw

theorem isProbabilityMeasure_treeInputLaw (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (a : ℕ → ℝ≥0) :
    IsProbabilityMeasure (treeInputLaw P a) := by
  unfold treeInputLaw
  infer_instance

def treeRealization (n : ℕ) (z : TreeInput) :=
  (prefixSample n z.1,coupledSplits (prefixSample n z.1) z.2)

theorem measurePreserving_treeRealization (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (a : ℕ → ℝ≥0) (n : ℕ) :
    MeasurePreserving (treeRealization n) (treeInputLaw P a)
      (sampleLaw P n ⊗ₘ updatedTree (symmetricShapes a) n) :=
  measurePreserving_prod (measurePreserving_prefix P n) (measurable_coupledSplits n)
      (map_coupledSplits_eq_updatedTree a)

theorem measurable_posteriorHaar (a : ℕ → ℝ≥0) (n : ℕ) (l : List Bool) :
    Measurable (fun w : TreeData n × SplitArray => posteriorHaar a w.1 w.2 l) := by
  have hu (j : List Bool) : Measurable
      (fun u => binaryMass (dirichletTree Bool u) j) :=
    (Kernel.measurable_coe _ (measurableSet_binaryCell j)).ennreal_toReal
  have hy (j : List Bool) : Measurable
      (fun y : TreeData n => binaryMass (meanPosteriorLaw a y) j) := by
    unfold binaryMass Measure.real
    simp_rw [fun y : TreeData n => meanPosteriorLaw_apply a y (measurableSet_binaryCell j)]
    exact (Kernel.measurable_coe (dirichletTree Bool)
      (measurableSet_binaryCell j)).lintegral_kernel.ennreal_toReal
  exact measurable_const.mul ((measurable_const.mul (((hu _).comp measurable_snd).sub
    ((hu _).comp measurable_snd))).sub (measurable_const.mul (((hy _).comp measurable_fst).sub
      ((hy _).comp measurable_fst))))

theorem measurable_bridgeMass (P : Measure (ℕ → Bool)) (l : List Bool) :
    Measurable (fun z => bridgeMass P z l) := by
  induction l with
  | nil => simp [bridgeMass]
  | cons b l ih =>
    have hm : Measurable (fun z => gaussianSplit P z l) := by
      unfold gaussianSplit splitLimit
      fun_prop
    cases b
    · simp only [bridgeMass]
      exact (ih.mul measurable_const).add (measurable_const.mul hm)
    simp only [bridgeMass]
    exact (ih.mul measurable_const).add (measurable_const.mul hm.neg)

theorem measurable_bridgeHaar (P : Measure (ℕ → Bool)) (l : List Bool) :
    Measurable (fun z => bridgeHaar P z l) :=
  measurable_const.mul ((measurable_bridgeMass P _).sub (measurable_bridgeMass P _))

end NonparametricBayes
