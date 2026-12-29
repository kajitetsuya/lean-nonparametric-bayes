/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletMoments
public import NonparametricBayes.Posterior.Posterior

/-! # Conditioning a Dirichlet process on an observed cell
GV (2017), Theorem 4.6, p. 62. The cell identity remains valid for
zero-mass events, without specifying any conditional law there.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

/-- The experiment which draws once from the parameter measure. -/
def sampleOnce (X : Type*) [MeasurableSpace X] : Kernel (ProbabilityMeasure X) X :=
  kernelOfRandomMeasure id measurable_id

instance : IsMarkovKernel (sampleOnce X) := by unfold sampleOnce; infer_instance

/-- The one-step predictive distribution is the normalized base. -/
theorem IsDirichletProcess.measure_bind_sampleOnce_eq (h : IsDirichletProcess α D)
    {s : Set X} (hs : MeasurableSet s) :
    (sampleOnce X ∘ₘ D) s = α s / α univ := by
  rw [Measure.bind_apply hs (sampleOnce X).aemeasurable]
  exact h.mean_eq hs

variable {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I]
    {f : X → I}

omit [Fintype I] in
/-- A point changes the shape of exactly its own label. -/
theorem partitionShape_add_dirac (hf : Measurable f) {i : I} {x : X} (hx : f x = i) :
    partitionShape f (α + Measure.dirac x) =
      Function.update (partitionShape f α) i (partitionShape f α i + 1) := by
  funext j
  by_cases hij : j = i
  · subst j
    rw [Function.update_self, partitionShape, add_apply,
      Measure.dirac_apply_of_mem (show x ∈ f ⁻¹' {i} from hx),
      ENNReal.toNNReal_add (measure_ne_top _ _) (by simp), ENNReal.toNNReal_one]
    rfl
  rw [Function.update_of_ne hij, partitionShape, add_apply,
    Measure.dirac_apply' _ (hf (measurableSet_singleton j))]
  simp [partitionShape, hx, Ne.symm hij]

/-- Joint law of the observed label and any measurable event in the
partition vector, valid even if the observed label is impossible. -/
theorem IsDirichletProcess.cell_joint_eq (h : IsDirichletProcess α D) (hf : Measurable f)
    (i : I) {B : Set (I → ℝ)} (hB : MeasurableSet B) :
    (∫⁻ p in partitionVector f ⁻¹' B, (p : Measure X) (f ⁻¹' {i}) ∂D) =
      dirichletLaw (Function.update (partitionShape f α) i (partitionShape f α i + 1)) B *
      (sampleOnce X ∘ₘ D) (f ⁻¹' {i}) := by
  have hu := hf (measurableSet_singleton i)
  rw [h.measure_bind_sampleOnce_eq hu]
  by_cases hz : α (f ⁻¹' {i}) = 0
  · rw [hz, ENNReal.zero_div, mul_zero]
    exact nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral _ _).trans_eq
      ((h.mean_eq hu).trans (by rw [hz, ENNReal.zero_div])))
  have hp : 0 < partitionShape f α i :=
    ENNReal.toNNReal_pos hz (measure_ne_top _ _)
  have hh := dirichlet_weighted_eq (partitionShape f α) i hp
    (h := B.indicator 1) (measurable_one.indicator hB)
  rw [partitionShape_total_eq hf, lintegral_indicator_one hB, ← h.2 I f hf,
    lintegral_map (show Measurable (fun p : I → ℝ =>
      B.indicator 1 p * ENNReal.ofReal (p i)) from
        (measurable_one.indicator hB).mul (measurable_pi_apply i).ennreal_ofReal)
      (measurable_partitionVector hf)] at hh
  rw [← lintegral_indicator (measurable_partitionVector hf hB)]
  refine (ENNReal.mul_div_cancel_right h.1 (measure_ne_top _ _)).symm.trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  congr 1
  conv_rhs => rw [← ENNReal.coe_toNNReal (measure_ne_top α (f ⁻¹' {i}))]
  refine Eq.trans (congrArg (fun z => z * α univ) (lintegral_congr ?_)) hh
  intro p
  by_cases he : partitionVector f p ∈ B
  · rw [indicator_of_mem (show p ∈ partitionVector f ⁻¹' B from he), indicator_of_mem he,
      Pi.one_apply, one_mul, partitionVector, ofReal_measureReal (measure_ne_top _ _)]
  rw [indicator_of_notMem (show p ∉ partitionVector f ⁻¹' B from he), indicator_of_notMem he, zero_mul]

end NonparametricBayes
