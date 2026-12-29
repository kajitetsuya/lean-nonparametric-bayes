/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardSums
public import NonparametricBayes.SpeciesSampling.NormalizedPosterior

/-! # The hazard representation for a Poisson process
GV (2017), Section 13.4, pp. 404–406. If the intensity has no mass at a fixed time, then the points of a Poisson process have different times. Thus the hazard representation of the survival function holds almost surely, if the expected number of jump times before a time is finite.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.PoissonHazards
open FinitePoisson HazardSums

variable {Y : Type*} [MeasurableSpace Y] {a : ℝ × Y → ℝ≥0∞}

/-- The sum of the first parts is a Poisson process with a finite intensity. -/
theorem law_range {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν] (m : ℕ) :
    (PoissonProcess.parts ν).map (fun ω => ∑ n ∈ Finset.range m, ω n) = FinitePoisson.law (∑ n ∈ Finset.range m, sfiniteSeq ν n) := by
  have hm : Measurable fun ω : ℕ → Measure X => ∑ n ∈ Finset.range m, ω n := Finset.measurable_fun_sum _ fun n _ => measurable_pi_apply n
  have : IsProbabilityMeasure ((PoissonProcess.parts ν).map fun ω => ∑ n ∈ Finset.range m, ω n) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine MeasureLaplace.law_ext fun f hf => ?_
  let g (N : Measure X) := expNeg (∫⁻ x, f x ∂N)
  have hg : Measurable g := measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have hi : iIndepFun (fun i (ω : ℕ → Measure X) => g (ω i)) (PoissonProcess.parts ν) :=
    iIndepFun_infinitePi (P := fun n => FinitePoisson.law (sfiniteSeq ν n)) (X := fun _ => g) fun _ => hg
  rw [lintegral_map hg hm,FinitePoisson.lintegral_law_eq_expNeg _ hf,lintegral_finsetSum_measure,
      expNeg_sum]
  have h₁ (ω : ℕ → Measure X) : g (∑ n ∈ Finset.range m, ω n) = ∏ n ∈ Finset.range m, g (ω n) := by
    simp only [g]
    rw [lintegral_finsetSum_measure,expNeg_sum]
  simp_rw [h₁]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi fun i => hg.comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact ((measurePreserving_eval_infinitePi (fun n => FinitePoisson.law (sfiniteSeq ν n))
      i).lintegral_comp hg).trans (FinitePoisson.lintegral_law_eq_expNeg _ hf)

/-- Independent points have different times if no time has a positive mass. -/
theorem ae_fst_injective (μ : Measure (ℝ × Y)) [IsFiniteMeasure μ]
    (h : ∀ x : ℝ, μ {z | z.1 = x} = 0) (k : ℕ) : ∀ᵐ y ∂(Measure.pi fun _ : Fin k => μ),
      Function.Injective fun i => (y i).1 := by
  have h₁ : NullSingletonClass (μ.map Prod.fst) := ⟨fun x => by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton x)]
    exact h x⟩
  have h₂ := NormalizedPosterior.ae_injective (α := μ.map Prod.fst) k
  rw [← Measure.pi_map_pi fun _ => measurable_fst.aemeasurable] at h₂
  have h₃ : Measurable fun (y : Fin k → ℝ × Y) i => (y i).1 := Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  exact ae_of_ae_map h₃.aemeasurable h₂

/-- The jump identity as a measurable event of finite measures. -/
theorem measurableSet_setOf_eq_failures (ha : Measurable a) (t : ℝ) :
    MeasurableSet
      {N : Measure (ℝ × Y) | failures a (selfKernel N) t+expNeg (through a (selfKernel N) t) =
        1} := by
  have h₁ : Measurable fun q : (Measure (ℝ × Y) × (ℝ × Y)) × (ℝ × Y) => {z : ℝ × Y | z.1 < q.1.2.1}.indicator a q.2 :=
    Measurable.ite (measurableSet_lt measurable_snd.fst measurable_fst.snd.fst) (ha.comp measurable_snd) measurable_const
  have h₂ : Measurable fun q : Measure (ℝ × Y) × (ℝ × Y) => before a (selfKernel q.1) q.2.1 := h₁.lintegral_kernel_prod_right' (κ := selfKernel.comap Prod.fst measurable_fst)
  have h₃ : Measurable fun q : Measure (ℝ × Y) × (ℝ × Y) => {z : ℝ × Y | z.1 ≤ t}.indicator (fun z => expNeg (before a (selfKernel q.1) z.1)*chance a z) q.2 :=
    Measurable.ite (measurableSet_le measurable_snd.fst measurable_const) ((measurable_expNeg.comp h₂).mul ((measurable_chance ha).comp measurable_snd)) measurable_const
  have h₄ : Measurable fun q : Measure (ℝ × Y) × (ℝ × Y) => {z : ℝ × Y | z.1 ≤ t}.indicator a q.2 := (ha.indicator (measurableSet_upto t)).comp measurable_snd
  exact (h₃.lintegral_kernel_prod_right'.add (measurable_expNeg.comp h₄.lintegral_kernel_prod_right')) (measurableSet_singleton 1)

/-- The jump identity for a Poisson process with a finite intensity. -/
theorem ae_law_eq_one (ha : Measurable a) (μ : Measure (ℝ × Y)) [IsFiniteMeasure μ]
    (h : ∀ x : ℝ, μ {z | z.1 = x} = 0) (t : ℝ) : ∀ᵐ N ∂FinitePoisson.law μ,
      failures a N t+expNeg (through a N t) = 1 := by
  have h₁ : ∀ᵐ N ∂FinitePoisson.law μ, failures a (selfKernel N) t+expNeg (through a (selfKernel N) t) = 1 := by
    refine (Measure.ae_sum_iff' (measurableSet_setOf_eq_failures ha t)).mpr fun k =>
        Measure.ae_smul_measure ?_ _
    refine (ae_map_iff (measurable_points k).aemeasurable
        (measurableSet_setOf_eq_failures ha t)).mpr ((ae_fst_injective μ h k).mono fun y hy => ?_)
    have h₂ : points y univ < ⊤ := by
      rw [← setLIntegral_one,setLIntegral_univ,lintegral_points y measurable_const]
      simp
    change failures a (selfKernel (points y)) t+expNeg (through a (selfKernel (points y)) t) = 1
    rw [selfKernel_apply h₂]
    exact finite_identity_eq_one ha y hy t
  filter_upwards [h₁,ae_ae_finite_lt μ] with N hN hN'
  rwa [selfKernel_apply hN'] at hN

/-- The jump identity for a Poisson process with an s-finite intensity. -/
theorem ae_ae_identity_eq_one (ha : Measurable a) (ν : Measure (ℝ × Y)) [SFinite ν]
    (h : ∀ x : ℝ, ν {z | z.1 = x} = 0) (t : ℝ)
      (hf : ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂ν ≠ ⊤) :
    ∀ᵐ ω ∂PoissonProcess.parts ν, failures a (Measure.sum ω) t+expNeg (through a (Measure.sum ω) t) = 1 := by
  have h₁ (m : ℕ) : ∀ᵐ ω ∂PoissonProcess.parts ν, failures a (∑ n ∈ Finset.range m, ω n) t+expNeg (through a (∑ n ∈ Finset.range m, ω n) t) = 1 := by
    have hm : Measurable fun ω : ℕ → Measure (ℝ × Y) => ∑ n ∈ Finset.range m, ω n := Finset.measurable_fun_sum _ fun n _ => measurable_pi_apply n
    have h₀ : ∀ᵐ N ∂(PoissonProcess.parts ν).map (fun ω => ∑ n ∈ Finset.range m, ω n), failures a N t+expNeg (through a N t) = 1 := by
      rw [law_range]
      refine ae_law_eq_one ha _ (fun x => ?_) t
      rw [sum_apply]
      exact Finset.sum_eq_zero fun n _ => (sfiniteSeq_le ν n).absolutelyContinuous (h x)
    exact ae_of_ae_map hm.aemeasurable h₀
  have hp : Measurable ({z : ℝ × Y | z.1 ≤ t}.indicator (chance a)) := (measurable_chance ha).indicator (measurableSet_upto t)
  have h₂ : ∀ᵐ ω ∂PoissonProcess.parts ν, ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂Measure.sum ω < ⊤ := by
    have h₃ : Measurable fun ω : ℕ → Measure (ℝ × Y) => ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂Measure.sum ω := (Measure.measurable_lintegral hp).comp PoissonProcess.measurable_sum
    refine ae_lt_top h₃ ?_
    have h₄ :=
        PoissonProcess.lintegral_parts_eq_lintegral_law ν
          (F := fun p => {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) p.1) (hp.comp measurable_fst)
    rw [h₄]
    have h₅ : ∫⁻ _ : Measure (ℝ × Y), (∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂ν) ∂PoissonProcess.law ν = ∫⁻ z, {z : ℝ × Y | z.1 ≤ t}.indicator (chance a) z ∂ν := by rw [lintegral_const,measure_univ,mul_one]
    exact ne_of_eq_of_ne h₅ hf
  filter_upwards [ae_all_iff.mpr h₁,ae_all_iff.mpr (PoissonProcess.ae_part_lt ν),h₂] with ω h₃ h₄ h₅
  exact sum_eq_one ha h₄ t h₃ h₅.ne

end NonparametricBayes.PoissonHazards
