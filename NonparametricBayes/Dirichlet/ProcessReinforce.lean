/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletReinforce
public import NonparametricBayes.Dirichlet.Reinforce
public import NonparametricBayes.Dirichlet.ProcessUpdate

/-! # Adding an independent gamma increment to a Dirichlet process
A constructive kernel for GV (2017), Theorem 4.6, p. 62. The extra shape
may be any nonnegative real number, including zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]
    {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] [DecidableEq I]
    {f : X → I}

omit [DecidableEq I] in
theorem partitionVector_sum (hf : Measurable f) (p : ProbabilityMeasure X) :
    ∑ i, partitionVector f p i = 1 := by
  unfold partitionVector Measure.real
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),
    sum_measure_preimage_singleton _ (fun i _ => hf (measurableSet_singleton i))]
  simp

theorem partitionVector_eq_reinforceVector (hf : Measurable f) (x : X)
    (z : (ProbabilityMeasure X × ℝ) × ℝ) (hz : 0 < z.1.2 ∧ 0 ≤ z.2) :
    partitionVector f (reinforce x z) =
      reinforceVector (f x) ((partitionVector f z.1.1,z.1.2),z.2) := by
  funext i
  have hp := add_pos_of_pos_of_nonneg hz.1 hz.2
  rw [reinforceVector_apply _ _ (partitionVector_sum hf z.1.1),
    partitionVector, reinforce_coe x z hz, Measure.real, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hz.1.le hp.le), ENNReal.toReal_ofReal (div_nonneg hz.2 hp.le),
    Measure.dirac_apply' _ (hf (measurableSet_singleton i))]
  by_cases h : f x = i
  · subst i
    simp [partitionVector, Measure.real]
  simp [h, Ne.symm h, partitionVector, Measure.real]

/-- Draw from D and use two independent gamma variables to determine the new
weight of the point mass. -/
def reinforceKernel (D : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure D]
    (a b : ℝ≥0) : Kernel X (ProbabilityMeasure X) :=
  samplerKernel ((D.prod (gammaCell a)).prod (gammaCell b)) reinforce measurable_reinforce

instance (D : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure D] (a b : ℝ≥0) :
    IsMarkovKernel (reinforceKernel D a b) := by unfold reinforceKernel; infer_instance

theorem IsDirichletProcess.map_partitionVector_eq_dirichletLaw (h : IsDirichletProcess α D)
    (hf : Measurable f)
    (b : ℝ≥0) (x : X) :
    (reinforceKernel D (α univ).toNNReal b x).map (partitionVector f) =
      dirichletLaw (insertMass (f x) (partitionShape f α, b)) := by
  let a := (α univ).toNNReal
  let M := (D.prod (gammaCell a)).prod (gammaCell b)
  let g := Prod.map (Prod.map (partitionVector f) (id : ℝ → ℝ)) (id : ℝ → ℝ)
  have hg : Measurable g := ((measurable_partitionVector hf).prodMap measurable_id).prodMap measurable_id
  have ht : ∑ i, partitionShape f α i = a := by
    simpa only [a, ENNReal.toNNReal_coe] using congrArg ENNReal.toNNReal
        (partitionShape_total_eq hf α)
  have hm : M.map g =
      ((dirichletLaw (partitionShape f α)).prod (gammaCell (∑ i, partitionShape f α i))).prod
        (gammaCell b) := by
    unfold M g
    rw [← Measure.map_prod_map _ _ ((measurable_partitionVector hf).prodMap measurable_id) measurable_id,
      ← Measure.map_prod_map _ _ (measurable_partitionVector hf) measurable_id,
      Measure.map_id, Measure.map_id, ht, h.2 I f hf]
  have hr : Measurable (reinforce x) := measurable_reinforce.comp (measurable_const.prodMk measurable_id)
  have hx : ∀ᵐ z ∂M, 0 < z.1.2 := by
    have ha : 0 < a := ENNReal.toNNReal_pos h.1 (measure_ne_top _ _)
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae
      ((gammaCell_support a).mono (fun _ ht => ht.2.mpr ha)))
  have hy : ∀ᵐ z ∂M, 0 ≤ z.2 := Measure.quasiMeasurePreserving_snd.ae
    ((gammaCell_support b).mono fun _ hb => hb.1)
  change (M.map (reinforce x)).map (partitionVector f) = _
  rw [Measure.map_map (measurable_partitionVector hf) hr, ← map_reinforceVector_eq_dirichletLaw,
      ← hm,
    Measure.map_map (measurable_reinforceVector _) hg]
  apply Measure.map_congr
  filter_upwards [hx, hy] with z hx' hy' using partitionVector_eq_reinforceVector hf x z ⟨hx',hy'⟩

end NonparametricBayes
