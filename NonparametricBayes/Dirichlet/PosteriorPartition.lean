/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.BlockMean

/-! # Posterior partition formula for Dirichlet process mixtures
GV (2017), Proposition 5.2, pp. 103–104. Unordered partitions are
indexed by their canonical largest-element representatives.
The signed formula uses two nonnegative tests. The condition on
the predictive integral makes their difference well defined.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {n : ℕ} {X : Type*} [MeasurableSpace X]
    {α : Measure X} {f : Fin n → X → ℝ≥0∞}

def partitionMean (α : Measure X) (f : Fin n → X → ℝ≥0∞) (g : X → ℝ≥0∞) :=
  ((∫⁻ x, g x ∂α) + ∑ p : ClassPlan n, mixturePartitionWeight α f p *
    ∑ j : p.Label, (classSize p j : ℝ≥0∞) * blockMean α p f g j) / (α univ+n)

theorem clusterMean_eq_partitionMean (hf : ∀ i, Measurable (f i)) (g : X → ℝ≥0∞)
    (hz : clusterSum α n f ∈ Ioo (0:ℝ≥0∞) ∞) :
    clusterMean α f g = partitionMean α f g := by
  rw [clusterMean,clusterSum_weighted hf g hz,ENNReal.mul_div_mul_right _ _ hz.1.ne' hz.2.ne]
  rfl

variable [IsFiniteMeasure α] {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D]

theorem IsDirichletProcess.clusterSum_mem_Ioo_zero (h : IsDirichletProcess α D)
    (hf : ∀ i, Measurable (f i)) (hz : (∫⁻ p, dpProduct f p ∂D) ∈ Ioo (0:ℝ≥0∞) ∞) :
    clusterSum α n f ∈ Ioo (0:ℝ≥0∞) ∞ := by
  have hs := dpScale_mem_Ioo_zero (a := α univ) ⟨pos_iff_ne_zero.mpr h.1,measure_lt_top _ _⟩ n
  rw [h.cluster_sum hf]
  exact ⟨pos_iff_ne_zero.mpr (mul_ne_zero hs.1.ne' hz.1.ne'),ENNReal.mul_lt_top hs.2 hz.2⟩

theorem IsDirichletProcess.lintegral_weightedUpdate_eq_partitionMean (h : IsDirichletProcess α D)
    (hf : ∀ i, Measurable (f i)) (hz : (∫⁻ p, dpProduct f p ∂D) ∈ Ioo (0:ℝ≥0∞) ∞)
    (F : Measure (ProbabilityMeasure X)) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, ∫⁻ x, g x ∂(p : Measure X) ∂weightedUpdate D (dpProduct f) F) =
      partitionMean α f g :=
  (h.lintegral_weightedUpdate_eq_clusterSum hf hz F hg).trans
      (clusterMean_eq_partitionMean hf g (h.clusterSum_mem_Ioo_zero hf hz))

theorem IsDirichletProcess.posterior_partition_real_eq (h : IsDirichletProcess α D)
    (hf : ∀ i, Measurable (f i)) (hz : (∫⁻ p, dpProduct f p ∂D) ∈ Ioo (0:ℝ≥0∞) ∞)
    (F : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure F] {g : X → ℝ} (hg : Measurable g)
    (hi : Integrable g (sampleOnce X ∘ₘ weightedUpdate D (dpProduct f) F)) :
    (∫ p, ∫ x, g x ∂(p : Measure X) ∂weightedUpdate D (dpProduct f) F) =
      (partitionMean α f (fun x => ENNReal.ofReal (g x))).toReal -
      (partitionMean α f (fun x => ENNReal.ofReal (-g x))).toReal := by
  rw [h.mixture_mean_real_eq hf hz F hg hi,
      clusterMean_eq_partitionMean hf _ (h.clusterSum_mem_Ioo_zero hf hz),
    clusterMean_eq_partitionMean hf _ (h.clusterSum_mem_Ioo_zero hf hz)]

theorem IsDirichletProcess.partition_formula_ae (h : IsDirichletProcess α D)
    {Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated Y (ProbabilityMeasure X)]
    {ν : Measure Y} [SFinite ν]
    {L : Kernel (Fin n → X) Y} [IsMarkovKernel L]
    {w : Y → Fin n → X → ℝ≥0∞}
    (hw : ∀ i, Measurable (fun z : Y × X => w z.1 i z.2))
    (hd : ∀ p, ∀ᵐ t ∂sampleIID X n p, L t = ν.withDensity (fun y => ∏ i, w y i (t i)))
    {R : Kernel Y (ProbabilityMeasure X)} [IsMarkovKernel R]
    (hR : IsPosterior D (L ∘ₖ sampleIID X n) R) :
    ∀ᵐ y ∂((L ∘ₖ sampleIID X n) ∘ₘ D),
      ∑ p, mixturePartitionWeight α (w y) p = 1 ∧
      (∀ g : X → ℝ≥0∞, Measurable g →
        (∫⁻ p, ∫⁻ x, g x ∂(p : Measure X) ∂R y) = partitionMean α (w y) g) ∧
      ∀ g : X → ℝ, Measurable g → Integrable g (sampleOnce X ∘ₘ R y) →
        (∫ p, ∫ x, g x ∂(p : Measure X) ∂R y) =
          (partitionMean α (w y) (fun x => ENNReal.ofReal (g x))).toReal -
          (partitionMean α (w y) (fun x => ENNReal.ofReal (-g x))).toReal := by
  filter_upwards [dpProduct_posterior_ae hw hd hR] with y hy
  have hf (i) : Measurable (w y i) := (hw i).comp measurable_prodMk_left
  refine ⟨sum_partitionWeight (h.clusterSum_mem_Ioo_zero hf hy.1),?_,?_⟩
  · intro g hg
    rw [hy.2]
    exact h.lintegral_weightedUpdate_eq_partitionMean hf hy.1 (R y) hg
  · intro g hg hi
    rw [hy.2] at hi ⊢
    exact h.posterior_partition_real_eq hf hy.1 (R y) hg hi

end NonparametricBayes
