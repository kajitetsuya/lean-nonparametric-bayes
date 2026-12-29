/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.PartitionEquiv
public import NonparametricBayes.Dirichlet.PartitionExpansion
public import NonparametricBayes.SpeciesSampling.LabeledPartition
public import NonparametricBayes.SpeciesSampling.SpeciesPosterior
public import NonparametricBayes.Mixture.FixedConcentration

/-! # Samples from a Dirichlet process and their partitions
The law of a sample from a Dirichlet process is a mixture over the partitions of the sample. Given the partition, the blocks have independent values from the base law. The posterior law of the number of clusters in a Dirichlet mixture model follows, as in (2) to (4) of Ascolani, Lijoi, Rebaudo, and Zanella, arXiv:2205.12924v1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat Classical
namespace NonparametricBayes.SamplePartition
open scoped RandomPartition
open PartitionSums BlockMeans ClusterPosterior

variable {n : ℕ} {X : Type*} [MeasurableSpace X]

/-- The products of the block weights agree for the two descriptions of a partition. -/
theorem planPrice_eq_prod (A : Measure X) (p : ClassPlan n) (f : Fin n → X → ℝ≥0∞) :
    planPrice A p f = ∏ q, weight f A (block p.relation q) := by
  have hrel (i j : Fin n) : (Quotient.mk p.relation i = Quotient.mk p.relation j) ↔ p.root i = p.root j := Quotient.eq
  have hb (j : Fin n) (hj : p.root j = j) : block p.relation (Quotient.mk p.relation j) = univ.filter fun i => p.root i = j := by
    ext i
    simp only [block,mem_filter,Finset.mem_univ,true_and]
    rw [hrel,hj]
  unfold planPrice blockPrice
  rw [prod_ite,prod_const_one,mul_one]
  refine prod_bij (fun j _ => Quotient.mk p.relation j) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i hi j hj h
    have h' := (hrel i j).mp h
    rwa [(mem_filter.mp hi).2,(mem_filter.mp hj).2] at h'
  · intro q _
    obtain ⟨i,rfl⟩ := Quotient.exists_rep q
    exact ⟨p.root i,mem_filter.mpr ⟨Finset.mem_univ _,p.fixed_eq i⟩,(hrel _ _).mpr (p.fixed_eq i)⟩
  · intro j hj
    have hj' := (mem_filter.mp hj).2
    have hne : (univ.filter fun i => p.root i = j) ≠ ∅ := (ne_empty_iff_nonempty.mpr ⟨j,mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩⟩)
    have hs : classSize p j = #(univ.filter fun i => p.root i = j) := by rw [classSize,card_filter]
    rw [hb j hj',weight,ite_eq_right hne,hs]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [blockFactor,prod_ite,prod_const_one,mul_one]

theorem clusterSum_setoids (A : Measure X) (f : Fin n → X → ℝ≥0∞) : clusterSum A n f = ∑ r : Setoid (Fin n), ∏ q, weight f A (block r q) := by
  rw [clusterSum_partitions]
  simp only [planPrice_eq_prod]
  exact (partitionEquiv n).sum_comp fun r => ∏ q, weight f A (block r q)

theorem weight_scale_eq (c : ℝ≥0∞) (Q : Measure X) (f : Fin n → X → ℝ≥0∞) (B : Finset (Fin n)) :
    weight f (c • Q) B = c*weight f Q B := by
  unfold weight
  split_ifs
  · rw [mul_zero]
  · rw [lintegral_smul_measure,smul_eq_mul,mul_left_comm]

/-- The law of a sample from a random probability measure with the law D. -/
def sampled (D : Measure (ProbabilityMeasure X)) (n : ℕ) : Measure (Fin n → X) := (finiteExperiment fun _ : Fin n => sampleOnce X) ∘ₘ D

instance (D : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure D] : IsProbabilityMeasure (sampled D n) := by unfold sampled; infer_instance

theorem lintegral_sampled (D : Measure (ProbabilityMeasure X)) {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂sampled D n = ∫⁻ p, dpProduct f p ∂D := by
  have m : Measurable fun x : Fin n → X => ∏ i, f i (x i) := Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [sampled,Measure.lintegral_bind (Kernel.aemeasurable _) m.aemeasurable]
  refine lintegral_congr fun p => ?_
  exact NonparametricBayes.lintegral_pi_prod (P := fun _ : Fin n => (p : Measure X)) hf

/-- The probability of a partition in a sample from a Dirichlet process, as in (2) of the paper. It does not depend on the base law. -/
def price (c : ℝ≥0∞) (r : Setoid (Fin n)) : ℝ≥0∞ := (dpScale c n)⁻¹*(c^Fintype.card (Quotient r)*∏ q, factor (block r q))

theorem lintegral_labels (Q : Measure X) [IsProbabilityMeasure Q] (r : Setoid (Fin n)) {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂RandomPartition.blockLabels Q r = ∏ q, ∫⁻ θ, ∏ i ∈ block r q, f i θ ∂Q := by
  have m : Measurable fun x : Fin n → X => ∏ i, f i (x i) := Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [RandomPartition.blockLabels,lintegral_map m (RandomPartition.measurable_blocks r),
    ← NonparametricBayes.lintegral_pi_prod (P := fun _ : Quotient r => Q) (f := fun q θ => ∏ i ∈ block r q, f i θ) fun q => Finset.measurable_fun_prod _ fun i _ => hf i]
  refine lintegral_congr fun z => ?_
  rw [← prod_fiberwise univ (fun i => Quotient.mk r i)]
  refine prod_congr rfl fun q _ => prod_congr rfl fun i hi => ?_
  exact congrArg (fun q => f i (z q)) (mem_filter.mp hi).2

/-- A sample from a Dirichlet process is a mixture over the partitions, and the blocks have independent values from the base law. -/
theorem sampled_eq {c : ℝ≥0} (hc : c ≠ 0) (Q : Measure X) [IsProbabilityMeasure Q] {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] (h : IsDirichletProcess (c • Q) D) (n : ℕ) :
    sampled D n = ∑ r : Setoid (Fin n), price c r • RandomPartition.blockLabels Q r := by
  have hs :=
      dpScale_mem_Ioo_zero (a := (c : ℝ≥0∞))
        ⟨ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc),ENNReal.coe_lt_top⟩ n
  have key {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂sampled D n = ∫⁻ x, ∏ i, f i (x i) ∂∑ r : Setoid (Fin n), price c r • RandomPartition.blockLabels Q r := by
    have h₁ := h.cluster_sum hf
    have hA : (c • Q) Set.univ = (c : ℝ≥0∞) := by rw [ENNReal.smul_def,smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [hA,clusterSum_setoids] at h₁
    rw [lintegral_sampled D hf,lintegral_finsetSum_measure]
    have h₂ (r : Setoid (Fin n)) : ∫⁻ x, ∏ i, f i (x i) ∂price c r • RandomPartition.blockLabels Q r = (dpScale c n)⁻¹*∏ q, weight f (c • Q) (block r q) := by
      rw [lintegral_smul_measure,lintegral_labels Q r hf,smul_eq_mul,price]
      have e : c • Q = (c : ℝ≥0∞) • Q := rfl
      rw [e]
      simp only [weight_scale_eq]
      simp only [weight_eq]
      rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ]
      ring
    rw [sum_congr rfl fun r _ => h₂ r,← mul_sum,h₁,← mul_assoc,ENNReal.inv_mul_cancel hs.1.ne' hs.2.ne,one_mul]
  have hrect {s : Fin n → Set X} (hs : ∀ i, MeasurableSet (s i)) (μ : Measure (Fin n → X)) : μ (Set.univ.pi s) = ∫⁻ x, ∏ i, (s i).indicator 1 (x i) ∂μ := by
    rw [← lintegral_indicator_one (MeasurableSet.univ_pi hs)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact (prod_eq_one fun i _ => Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i,hi⟩ : ∃ i, x i ∉ s i := by
        by_contra hn
        push Not at hn
        exact hx fun i _ => hn i
      exact (prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s,hs,rfl⟩
    have hs' : ∀ i, MeasurableSet (s i) := fun i => hs i (Set.mem_univ i)
    rw [hrect hs',hrect hs']
    exact key fun i => measurable_one.indicator (hs' i)
  · have := key (f := fun _ _ => 1) fun _ => measurable_const
    simpa using this

/-- The number of different values in a sample. -/
def clusters (x : Fin n → X) : ℕ := #(univ.image x)

omit [MeasurableSpace X] in
theorem clusters_eq (x : Fin n → X) : clusters x = Fintype.card (Quotient (Setoid.ker x)) := by
  rw [Fintype.card_congr (Setoid.quotientKerEquivRange x),clusters,← Set.toFinset_range,Set.toFinset_card]

omit [MeasurableSpace X] in
theorem clusters_le (x : Fin n → X) : clusters x ≤ n := card_image_le.trans (by rw [card_univ,Fintype.card_fin])

/-- If the base law has no atoms, then different blocks have different values. -/
theorem ae_ker_eq [MeasurableEq X] (Q : Measure X) [IsProbabilityMeasure Q] [NullSingletonClass Q]
    (r : Setoid (Fin n)) : ∀ᵐ x ∂RandomPartition.blockLabels Q r, Setoid.ker x = r := by
  have hm : MeasurableSet {x : Fin n → X | Setoid.ker x = r} := SpeciesSampling.measurable_ties (measurableSet_singleton r)
  rw [RandomPartition.blockLabels,ae_map_iff (p := fun x => Setoid.ker x = r) (RandomPartition.measurable_blocks r).aemeasurable hm]
  have h₁ : ∀ᵐ z ∂Measure.pi fun _ : Quotient r => Q, ∀ p q : Quotient r, p ≠ q → z p ≠ z q := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ?_
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun _ h => absurd hpq h
    have hi : IndepFun (fun z : Quotient r → X => z p) (fun z => z q) (Measure.pi fun _ : Quotient r => Q) := (iIndepFun_pi (X := fun _ : Quotient r => (id : X → X)) fun _ => measurable_id.aemeasurable).indepFun hpq
    have he := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply p).aemeasurable (measurable_pi_apply q).aemeasurable).mp hi
    rw [(measurePreserving_eval (fun _ : Quotient r => Q) p).map_eq,(measurePreserving_eval (fun _ : Quotient r => Q) q).map_eq] at he
    have hd : MeasurableSet {y : X × X | y.1 = y.2} := measurableSet_eq_fun measurable_fst measurable_snd
    have h₀ : (Q.prod Q) {y : X × X | y.1 = y.2} = 0 := by
      rw [Measure.prod_apply hd]
      refine (lintegral_congr fun x => ?_).trans lintegral_zero
      have : Prod.mk x ⁻¹' {y : X × X | y.1 = y.2} = {x} := by
        ext y
        exact ⟨fun h => Eq.symm h,fun h => Eq.symm h⟩
      rw [this,measure_singleton]
    rw [← he,Measure.map_apply ((measurable_pi_apply p).prodMk (measurable_pi_apply q)) hd] at h₀
    have : ∀ᵐ z ∂Measure.pi fun _ : Quotient r => Q, z p ≠ z q := by
      rw [ae_iff]
      simpa using h₀
    exact this.mono fun z hz _ => hz
  refine h₁.mono fun z hz => Setoid.ext fun i j => ?_
  change z (Quotient.mk r i) = z (Quotient.mk r j) ↔ _
  constructor
  · intro h
    by_contra hn
    exact hz _ _ (fun e => hn (Quotient.exact e)) h
  · exact fun h => congrArg z (Quotient.sound h)

theorem scale_eq {α : ℝ} (hα : 0 < α) (n : ℕ) : dpScale (ENNReal.ofReal α) n = ENNReal.ofReal (∏ i ∈ range n, (α+i)) := by
  induction n with
  | zero => simp [dpScale]
  | succ n ih =>
    rw [dpScale,ih,prod_range_succ,ENNReal.ofReal_mul (prod_nonneg fun i _ => by positivity),ENNReal.ofReal_add hα.le (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

/-- The evidence of s clusters under a sample from a Dirichlet process. -/
theorem lintegral_sampled_eq_ofReal_pow [MeasurableEq X] {α : ℝ} (hα : 0 < α) (Q : Measure X)
    [IsProbabilityMeasure Q] [NullSingletonClass Q] {D : Measure (ProbabilityMeasure X)}
      [IsProbabilityMeasure D] (h : IsDirichletProcess (α.toNNReal • Q) D)
    {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (s : ℕ) :
    ∫⁻ x, (if clusters x = s then ∏ i, f i (x i) else 0) ∂sampled D n = ENNReal.ofReal (α^s/∏ i ∈ range n, (α+i))*partitionSum (weight f Q) s := by
  have hp : 0 < ∏ i ∈ range n, (α+i) := prod_pos fun i _ => by positivity
  rw [sampled_eq (Real.toNNReal_pos.mpr hα).ne' Q h n,lintegral_finsetSum_measure,partitionSum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h₁ : ∫⁻ x, (if clusters x = s then ∏ i, f i (x i) else 0) ∂RandomPartition.blockLabels Q r = ∫⁻ x, (if Fintype.card (Quotient r) = s then ∏ i, f i (x i) else 0) ∂RandomPartition.blockLabels Q r := by
    refine lintegral_congr_ae ((ae_ker_eq Q r).mono fun x hx => ?_)
    change (if clusters x = s then _ else _) = _
    rw [clusters_eq,hx]
  rw [lintegral_smul_measure,h₁,smul_eq_mul]
  by_cases hr : Fintype.card (Quotient r) = s
  · simp only [ite_eq_left hr]
    rw [lintegral_labels Q r hf,price,show ((α.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal α from rfl,scale_eq hα,hr,div_eq_mul_inv,ENNReal.ofReal_mul (pow_nonneg hα.le _),ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_pow hα.le]
    simp only [weight_eq]
    rw [prod_mul_distrib]
    ring
  · simp only [ite_eq_right hr]
    simp

/-- In the Dirichlet mixture model, the posterior probability of s clusters is the ratio of the joint masses. The concentration parameter has the law π₀, and D α is a Dirichlet process with the base measure α • Q. -/
theorem posterior_model_eq [MeasurableEq X] (π₀ : Measure ℝ) (Q : Measure X)
    [IsProbabilityMeasure Q] [NullSingletonClass Q] (D : ℝ → Measure (ProbabilityMeasure X))
      [∀ α, IsProbabilityMeasure (D α)]
    (hD : ∀ᵐ α ∂π₀, 0 < α ∧ IsDirichletProcess (α.toNNReal • Q) (D α)) {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (s : ℕ) :
    ClusterPosterior.posterior π₀ f Q s = (∫⁻ α, ∫⁻ x, (if clusters x = s then ∏ i, f i (x i) else 0) ∂sampled (D α) n ∂π₀)/∫⁻ α, ∫⁻ x, ∏ i, f i (x i) ∂sampled (D α) n ∂π₀ := by
  have hm (s : ℕ) : Measurable fun α : ℝ => ENNReal.ofReal (α^s/∏ i ∈ range n, (α+i)) := by
    have : Measurable fun α : ℝ => ∏ i ∈ range n, (α+i) := Finset.measurable_fun_prod _ fun i _ => measurable_id.add_const _
    exact ((measurable_id.pow_const s).div this).ennreal_ofReal
  have h₁ (s : ℕ) : ∫⁻ α, ∫⁻ x, (if clusters x = s then ∏ i, f i (x i) else 0) ∂sampled (D α) n ∂π₀ = evidence π₀ f Q s := by
    rw [evidence,concentration,Fintype.card_fin,← lintegral_mul_const _ (hm s)]
    exact lintegral_congr_ae (hD.mono fun α h => lintegral_sampled_eq_ofReal_pow h.1 Q h.2 hf s)
  have hc (s : ℕ) : MeasurableSet {x : Fin n → X | clusters x = s} := by
    have : {x : Fin n → X | clusters x = s} = (fun x : Fin n → X => Setoid.ker x) ⁻¹' {r | Fintype.card (Quotient r) = s} := by
      ext x
      simp [clusters_eq]
    rw [this]
    exact SpeciesSampling.measurable_ties (.of_discrete)
  have mf : Measurable fun x : Fin n → X => ∏ i, f i (x i) := Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have h₂ : ∫⁻ α, ∫⁻ x, ∏ i, f i (x i) ∂sampled (D α) n ∂π₀ = ∑ k ∈ range (n+1), evidence π₀ f Q k := by
    simp only [evidence,concentration,Fintype.card_fin]
    simp only [← lintegral_mul_const _ (hm _)]
    rw [← lintegral_finsetSum _ fun k _ => (hm k).mul_const _]
    refine lintegral_congr_ae (hD.mono fun α h => ?_)
    change ∫⁻ x, ∏ i, f i (x i) ∂sampled (D α) n = ∑ k ∈ range (n+1), ENNReal.ofReal (α^k/∏ i ∈ range n, (α+i))*partitionSum (weight f Q) k
    rw [← sum_congr rfl fun k _ => lintegral_sampled_eq_ofReal_pow h.1 Q h.2 hf k,
        ← lintegral_finsetSum _ fun k _ => Measurable.ite (hc k) mf measurable_const]
    refine lintegral_congr fun x => ?_
    rw [sum_ite_eq (range (n+1)) (clusters x) fun _ => ∏ i, f i (x i),ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (clusters_le x)))]
  rw [h₁,h₂,ClusterPosterior.posterior,Fintype.card_fin]

end NonparametricBayes.SamplePartition
end
