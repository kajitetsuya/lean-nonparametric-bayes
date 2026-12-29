/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.BlockPrice
public import NonparametricBayes.Dirichlet.ClusterMean

/-! # The unordered partition expansion for Dirichlet mixtures
GV (2017), Proposition 4.7, p. 65, and Proposition 5.2, pp. 103–104.
Group all attachments to one block before summing over partitions.
The formula with one extra factor avoids division by block integrals.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {n : ℕ} {X : Type*} [MeasurableSpace X]
    (α : Measure X) (p : ClassPlan n) (g : X → ℝ≥0∞) (f : Fin n → X → ℝ≥0∞)

theorem planPrice_sum_attach :
    (∑ j : p.Label, planPrice α (p.insert (some j)) (Fin.cons g f)) =
      ∑ i, planPrice α p (joinFactor g f i) := by
  rw [← Finset.sum_fiberwise Finset.univ p.label]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : classSize p j = (Finset.univ.filter (fun i => p.label i = j)).card := by
    simp [classSize,Subtype.ext_iff,ClassPlan.label]
  rw [planPrice_eq_classSize,hs,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : p.root i = j.val := congrArg Subtype.val (Finset.mem_filter.mp hi).2
  have hu := planPrice_join α p g f i
  rw [he] at hu
  exact hu.symm

theorem planPrice_sum_cons :
    (∑ q : ClassPlan (n+1), planPrice α q (Fin.cons g f)) =
      (∫⁻ x, g x ∂α) * (∑ p : ClassPlan n, planPrice α p f) +
        ∑ i, ∑ p : ClassPlan n, planPrice α p (joinFactor g f i) := by
  let e := Equiv.ofBijective _ (ClassPlan.insert_bijective (n := n))
  rw [← e.sum_comp (fun q => planPrice α q (Fin.cons g f)),
    Fintype.sum_sigma,Finset.mul_sum,Finset.sum_comm (s := Finset.univ (α := Fin n)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  change (∑ k : Option q.Label, planPrice α (q.insert k) (Fin.cons g f)) = _
  rw [Fintype.sum_option,planPrice_singleton,planPrice_sum_attach]

theorem clusterSum_partitions :
    clusterSum α n f = ∑ p : ClassPlan n, planPrice α p f := by
  induction n with
  | zero =>
    let _ : Unique (ClassPlan 0) :=
      ⟨⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩⟩,fun _ => ClassPlan.ext fun i => Fin.elim0 i⟩
    rw [Fintype.sum_unique,clusterSum]
    simp [planPrice]
  | succ k ih =>
    have he : Fin.cons (f 0) (fun j => f j.succ) = f := by
      ext i
      cases i using Fin.cases <;> simp
    rw [clusterSum]
    simp_rw [ih]
    exact (planPrice_sum_cons α (f 0) (fun j => f j.succ)).symm.trans (by rw [he])

variable {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

theorem IsDirichletProcess.lintegral_weightedUpdate_eq (h : IsDirichletProcess α D)
    {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hz : (∫⁻ p, dpProduct f p ∂D) ∈ Ioo (0:ℝ≥0∞) ∞)
    (F : Measure (ProbabilityMeasure X)) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, ∫⁻ x, g x ∂(p : Measure X) ∂weightedUpdate D (dpProduct f) F) =
      (∑ p : ClassPlan (n+1), planPrice α p (Fin.cons g f)) /
        ((α univ+n) * ∑ p : ClassPlan n, planPrice α p f) := by
  rw [h.lintegral_weightedUpdate_eq_clusterSum hf hz F hg,clusterSum_partitions,
      clusterSum_partitions]

end NonparametricBayes
