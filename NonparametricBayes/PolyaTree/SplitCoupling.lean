/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.GammaCountCoupling
public import NonparametricBayes.PolyaTree.SplitCenter

/-! # A measurable coupling for all count-updated splits
Castillo (2017), Theorem 3, pp. 2080–2081. Every data vector
is allowed. The source law is independent of both the sample
size and the observations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace NonparametricBayes

abbrev SplitSource := List Bool → Bool → ℝ × ℝ

attribute [local instance] gammaSource_probability

def splitSourceLaw (a : ℕ → ℝ≥0) : Measure SplitSource :=
  Measure.infinitePi (fun l => Measure.pi (fun _ : Bool => gammaSource (a l.length)))

theorem splitSource_probability (a : ℕ → ℝ≥0) : IsProbabilityMeasure (splitSourceLaw a) := by
  unfold splitSourceLaw
  infer_instance

/-- The standard normal array computed from the source of randomness for the splits. -/
def normalArray (u : SplitSource) (l : List Bool) (b : Bool) := normalCoordinate (u l b)

theorem measurable_normalArray : Measurable normalArray := by
  exact Measurable.of_eval fun l => Measurable.of_eval fun b => measurable_normalCoordinate.comp
    ((measurable_pi_apply b).comp (measurable_pi_apply l))

theorem normalArray_law (a : ℕ → ℝ≥0) :
    (splitSourceLaw a).map normalArray =
      Measure.infinitePi (fun _ : List Bool => Measure.pi (fun _ : Bool => gaussianReal 0 1)) := by
  let f := fun _ : List Bool => fun z : Bool → ℝ × ℝ => fun i => normalCoordinate (z i)
  have hm (l) : Measurable (f l) :=
    Measurable.of_eval fun i => measurable_normalCoordinate.comp (measurable_pi_apply _)
  have he (l : List Bool) : (Measure.pi (fun _ : Bool => gammaSource (a l.length))).map (f l) =
      Measure.pi (fun _ : Bool => gaussianReal 0 1) := by
    rw [show f l = (fun z : Bool → ℝ × ℝ => fun i => normalCoordinate (z i)) from rfl,
      Measure.pi_map_pi (f := fun _ => normalCoordinate)
        (fun _ => measurable_normalCoordinate.aemeasurable)]
    simp_rw [normalCoordinate_law]
  exact (Measure.infinitePi_map_pi _ (f := f) hm).trans (congrArg Measure.infinitePi (funext he))

def GoodSource (u : SplitSource) := ∀ l i, (u l i).2 ∈ Ioo (0:ℝ) 1

theorem splitSource_good (a : ℕ → ℝ≥0) : ∀ᵐ u ∂splitSourceLaw a, GoodSource u := by
  unfold splitSourceLaw GoodSource
  refine ae_all_iff.mpr fun l => ?_
  have he := measurePreserving_eval_infinitePi
    (fun l : List Bool => Measure.pi (fun _ : Bool => gammaSource (a l.length))) l
  apply he.quasiMeasurePreserving.ae (p := fun z => ∀ i : Bool, (z i).2 ∈ Ioo (0:ℝ) 1)
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval (fun _ : Bool => gammaSource (a l.length)) i).quasiMeasurePreserving.ae
    (gammaSource_good _)

variable {n : ℕ}

def nodeCounts (y : TreeData n) (l : List Bool) (i : Bool) := (routedLabels y l).count i

def coupledNode (k : Bool → ℕ) (z : Bool → ℝ × ℝ) :=
  proportions (fun i => countDraw (k i) (z i))

def coupledSplits (y : TreeData n) (u : SplitSource) (l : List Bool) :=
  coupledNode (nodeCounts y l) (u l)

theorem measurable_nodeCounts (n : ℕ) (l : List Bool) (i : Bool) :
    Measurable (fun y : TreeData n => nodeCounts y l i) :=
  measurable_of_window (k := l.length+1) fun _ _ hy => by
    rw [nodeCounts,nodeCounts,routedLabels_window hy (Nat.lt_succ_self l.length)]

theorem measurable_coupledNode (k : Bool → ℕ) : Measurable (coupledNode k) := by
  apply measurable_proportions.comp
  exact Measurable.of_eval fun i =>
    measurable_countDraw.comp (measurable_const.prodMk (measurable_pi_apply i))

theorem measurable_coupledSplits (n : ℕ) :
    Measurable (Function.uncurry (coupledSplits (n := n))) := by
  refine Measurable.of_eval fun l => measurable_proportions.comp (Measurable.of_eval fun i => ?_)
  exact measurable_countDraw.comp (((measurable_nodeCounts n l i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp ((measurable_pi_apply l).comp measurable_snd)))

theorem coupledNode_law (a : ℝ≥0) (k : Bool → ℕ) :
    (Measure.pi (fun _ : Bool => gammaSource a)).map (coupledNode k) =
      dirichletLaw (fun i => a+k i) := by
  let g := fun i => countDraw (k i)
  have hm (i) : Measurable (g i) :=
    measurable_countDraw.comp (measurable_const.prodMk measurable_id)
  have he := Measure.pi_map_pi (μ := fun _ : Bool => gammaSource a) (f := g)
    (fun i => (hm i).aemeasurable)
  unfold g at he
  simp_rw [countDraw_law] at he
  have hT : Measurable (fun x : Bool → ℝ × ℝ => fun i => countDraw (k i) (x i)) :=
    Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  rw [dirichletLaw,← he,Measure.map_map measurable_proportions hT]
  rfl

theorem coupledSplits_law (a : ℕ → ℝ≥0) (y : TreeData n) :
    (splitSourceLaw a).map (coupledSplits y) = updatedTree (symmetricShapes a) n y := by
  let f := fun l => coupledNode (nodeCounts y l)
  have hm (l) : Measurable (f l) := measurable_coupledNode _
  have he (l : List Bool) : (Measure.pi (fun _ : Bool => gammaSource (a l.length))).map (f l) =
      dirichletLaw (updatedNodeShape (symmetricShapes a) y l) :=
    coupledNode_law _ _
  exact (Measure.infinitePi_map_pi _ (f := f) hm).trans (congrArg Measure.infinitePi (funext he))

end NonparametricBayes
