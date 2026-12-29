/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.MeasureLaplace
public import Mathlib.Probability.Distributions.Poisson.Basic
public import NonparametricBayes.Contraction.Product

/-! # The counts of a Poisson process
GV (2017), Definition J.1, p. 592. The numbers of points in disjoint sets are independent, and the number of points in a set with a finite intensity has a Poisson distribution. Only s-finite intensities are needed, and the space may be any measurable space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.PoissonCounts
open FinitePoisson

/-- A vector as a measure on its indices. -/
def vectorMeasure {k : ℕ} (x : Fin k → ℝ≥0∞) : Measure (Fin k) := ∑ i, x i • Measure.dirac i

theorem lintegral_vector {k : ℕ} (x f : Fin k → ℝ≥0∞) : ∫⁻ i, f i ∂vectorMeasure x = ∑ i, x i*f i := by
  rw [vectorMeasure,lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]

theorem measure_vectorMeasure_singleton_eq {k : ℕ} (x : Fin k → ℝ≥0∞) (i : Fin k) :
    vectorMeasure x {i} = x i := by
  rw [← lintegral_indicator_one (measurableSet_singleton i),lintegral_vector]
  simp [indicator_apply]

theorem measurable_vector (k : ℕ) : Measurable (vectorMeasure (k := k)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h (x : Fin k → ℝ≥0∞) : vectorMeasure x A = ∑ i, x i*A.indicator 1 i := by rw [← lintegral_indicator_one hA,lintegral_vector]
  simp_rw [h]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).mul_const _

/-- The Laplace transform determines the law of a vector in [0,∞]^k. -/
theorem vector_ext {k : ℕ} {μ ν : Measure (Fin k → ℝ≥0∞)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : Fin k → ℝ≥0∞, ∫⁻ x, ∏ i, expNeg (x i*f i) ∂μ = ∫⁻ x, ∏ i, expNeg (x i*f i) ∂ν) : μ = ν := by
  have hv := measurable_vector k
  have : IsProbabilityMeasure (μ.map vectorMeasure) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map vectorMeasure) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have h₁ : μ.map vectorMeasure = ν.map vectorMeasure := by
    refine MeasureLaplace.law_ext fun f hf => ?_
    have h₂ : Measurable fun N : Measure (Fin k) => expNeg (∫⁻ x, f x ∂N) := measurable_expNeg.comp (Measure.measurable_lintegral hf)
    rw [lintegral_map h₂ hv,lintegral_map h₂ hv]
    simp_rw [lintegral_vector,expNeg_sum]
    exact h f
  have h₃ : Measurable fun (N : Measure (Fin k)) (i : Fin k) => N {i} := Measurable.of_eval fun i => Measure.measurable_coe (measurableSet_singleton i)
  have h₄ : (fun (N : Measure (Fin k)) (i : Fin k) => N {i}) ∘ vectorMeasure = id := by
    funext x i
    exact measure_vectorMeasure_singleton_eq x i
  have h₅ := congrArg (Measure.map fun (N : Measure (Fin k)) (i : Fin k) => N {i}) h₁
  rwa [Measure.map_map h₃ hv,Measure.map_map h₃ hv,h₄,Measure.map_id,Measure.map_id] at h₅

variable {X : Type*} [MeasurableSpace X]

/-- The transform of the number of points in a set. -/
theorem lintegral_law_eq_expNeg (ν : Measure X) [SFinite ν] {A : Set X} (hA : MeasurableSet A)
    (t : ℝ≥0∞) : ∫⁻ N, expNeg (N A*t) ∂PoissonProcess.law ν = expNeg (ν A*(1-expNeg t)) := by
  have h :=
      PoissonProcess.lintegral_law_eq_expNeg ν (f := A.indicator fun _ => t)
        (measurable_const.indicator hA)
  have h₁ (N : Measure X) : ∫⁻ x, A.indicator (fun _ => t) x ∂N = N A*t := by rw [lintegral_indicator_const hA,mul_comm]
  have h₂ : (fun x => 1-expNeg (A.indicator (fun _ => t) x)) = A.indicator fun _ => 1-expNeg t := by
    funext x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx,expNeg_zero]
  simp_rw [h₁] at h
  rw [h,h₂,lintegral_indicator_const hA,mul_comm]

/-- The transform of the numbers of points in disjoint sets. -/
theorem counts_laplace_eq (ν : Measure X) [SFinite ν] {k : ℕ} {A : Fin k → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) (t : Fin k → ℝ≥0∞) :
    ∫⁻ N, ∏ i, expNeg (N (A i)*t i) ∂PoissonProcess.law ν = ∏ i, expNeg (ν (A i)*(1-expNeg (t i))) := by
  have hm (s : Fin k → ℝ≥0∞) : Measurable fun x => ∑ i, (A i).indicator (fun _ => s i) x := Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hA i)
  have h₁ (s : Fin k → ℝ≥0∞) (N : Measure X) : ∫⁻ x, ∑ i, (A i).indicator (fun _ => s i) x ∂N = ∑ i, N (A i)*s i := by
    rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hA i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_indicator_const (hA i),mul_comm]
  have h₂ (x : X) : 1-expNeg (∑ i, (A i).indicator (fun _ => t i) x) = ∑ i, (A i).indicator (fun _ => 1-expNeg (t i)) x := by
    by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i,hi⟩ := hx
      have h₃ (s : Fin k → ℝ≥0∞) : ∑ j, (A j).indicator (fun _ => s j) x = s i := by
        rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (s := A j) (fun h => Set.disjoint_left.mp (hd hj) h hi) _) fun h => (h (Finset.mem_univ i)).elim]
        exact indicator_of_mem (s := A i) hi _
      rw [h₃,h₃]
    · have h₃ (s : Fin k → ℝ≥0∞) : ∑ j, (A j).indicator (fun _ => s j) x = 0 := Finset.sum_eq_zero fun j _ => indicator_of_notMem (s := A j) (fun h => hx ⟨j,h⟩) _
      rw [h₃,h₃,expNeg_zero,tsub_self]
  have h := PoissonProcess.lintegral_law_eq_expNeg ν (hm t)
  simp_rw [h₁,h₂,h₁,expNeg_sum] at h
  exact h

/-- The numbers of points in disjoint sets are independent. The intensities of the sets may be infinite. -/
theorem counts_independent_eq (ν : Measure X) [SFinite ν] {k : ℕ} {A : Fin k → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Function.onFun Disjoint A)) :
    (PoissonProcess.law ν).map (fun N i => N (A i)) = Measure.pi fun i => (PoissonProcess.law ν).map fun N => N (A i) := by
  have hm : Measurable fun (N : Measure X) i => N (A i) := Measurable.of_eval fun i => Measure.measurable_coe (hA i)
  have : IsProbabilityMeasure ((PoissonProcess.law ν).map fun N i => N (A i)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have (i : Fin k) : IsProbabilityMeasure ((PoissonProcess.law ν).map fun N => N (A i)) := (Measure.isProbabilityMeasure_map_iff (Measure.measurable_coe (hA i)).aemeasurable).mpr inferInstance
  refine vector_ext fun t => ?_
  have h₁ (i : Fin k) : Measurable fun y : ℝ≥0∞ => expNeg (y*t i) := measurable_expNeg.comp (measurable_id.mul_const _)
  have h₂ : Measurable fun x : Fin k → ℝ≥0∞ => ∏ i, expNeg (x i*t i) := Finset.measurable_fun_prod _ fun i _ => (h₁ i).comp (measurable_pi_apply i)
  rw [lintegral_map h₂ hm,counts_laplace_eq ν hA hd t,lintegral_pi_prod h₁]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_map (h₁ i) (Measure.measurable_coe (hA i)),lintegral_law_eq_expNeg ν (hA i)]

/-- The transform of a Poisson distribution. -/
theorem lintegral_poissonMeasure_eq_expNeg (r : ℝ≥0) (t : ℝ≥0∞) : ∫⁻ j,
    expNeg ((j : ℝ≥0∞)*t) ∂poissonMeasure r = expNeg (r*(1-expNeg t)) := by
  have h :=
      FinitePoisson.lintegral_law_eq_expNeg (r • Measure.dirac ()) (f := fun _ => t)
        measurable_const
  have hm : Measurable fun N : Measure Unit => expNeg (∫⁻ _, t ∂N) := measurable_expNeg.comp (Measure.measurable_lintegral measurable_const)
  rw [FinitePoisson.lintegral_law _ hm] at h
  have h₁ : (r • Measure.dirac () : Measure Unit) univ = r := by simp
  simp_rw [lintegral_points _ measurable_const] at h
  simp only [lintegral_const,h₁,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Measure.pi_univ,Finset.prod_const] at h
  rw [mul_comm (r : ℝ≥0∞),← h,lintegral_countable']
  refine tsum_congr fun j => ?_
  have h₂ : poissonMeasure r {j} = expNeg r/(j.factorial : ℝ≥0∞)*(r : ℝ≥0∞)^j := by
    have hr : expNeg r = ENNReal.ofReal (Real.exp (-r)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact expNeg_ofReal (NNReal.coe_nonneg r)
    rw [poissonMeasure_singleton,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_pow (NNReal.coe_nonneg r),ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_natCast,hr,div_eq_mul_inv,div_eq_mul_inv,mul_right_comm]
  rw [h₂,weight,h₁]
  ring

/-- The number of points in a set with a finite intensity has a Poisson distribution. -/
theorem map_measure_eq_map_poissonMeasure (ν : Measure X) [SFinite ν] {A : Set X}
    (hA : MeasurableSet A) (hf : ν A ≠ ⊤) : (PoissonProcess.law ν).map (fun N => N A) =
      (poissonMeasure (ν A).toNNReal).map fun j : ℕ => (j : ℝ≥0∞) := by
  have hc : Measurable fun j : ℕ => (j : ℝ≥0∞) := Measurable.of_discrete
  have hm : Measurable fun N : Measure X => N A := Measure.measurable_coe hA
  have m₁ : Measurable fun (y : ℝ≥0∞) (_ : Fin 1) => y := Measurable.of_eval fun _ => measurable_id
  have h₁ : ((PoissonProcess.law ν).map fun N => N A).map (fun y (_ : Fin 1) => y) = ((poissonMeasure (ν A).toNNReal).map fun j : ℕ => (j : ℝ≥0∞)).map fun y (_ : Fin 1) => y := by
    have : IsProbabilityMeasure ((PoissonProcess.law ν).map fun N => N A) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure ((poissonMeasure (ν A).toNNReal).map fun j : ℕ => (j : ℝ≥0∞)) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (((PoissonProcess.law ν).map fun N => N A).map fun y (_ : Fin 1) => y) := (Measure.isProbabilityMeasure_map_iff m₁.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (((poissonMeasure (ν A).toNNReal).map fun j : ℕ => (j : ℝ≥0∞)).map fun y (_ : Fin 1) => y) := (Measure.isProbabilityMeasure_map_iff m₁.aemeasurable).mpr inferInstance
    refine vector_ext fun t => ?_
    have h₂ : Measurable fun x : Fin 1 → ℝ≥0∞ => ∏ i, expNeg (x i*t i) := Finset.measurable_fun_prod _ fun i _ => measurable_expNeg.comp ((measurable_pi_apply i).mul_const _)
    have h₃ : Measurable fun y : ℝ≥0∞ => expNeg (y*t 0) := measurable_expNeg.comp (measurable_id.mul_const _)
    rw [lintegral_map h₂ m₁,lintegral_map h₂ m₁]
    simp only [Finset.univ_unique,Fin.default_eq_zero,Finset.prod_singleton]
    rw [lintegral_map h₃ hm,lintegral_map h₃ hc,lintegral_law_eq_expNeg ν hA,
        lintegral_poissonMeasure_eq_expNeg,ENNReal.coe_toNNReal hf]
  have h₄ := congrArg (Measure.map fun x : Fin 1 → ℝ≥0∞ => x 0) h₁
  rw [Measure.map_map (measurable_pi_apply 0) m₁,Measure.map_map (measurable_pi_apply 0) m₁] at h₄
  exact (Measure.map_id.symm.trans h₄).trans Measure.map_id

end NonparametricBayes.PoissonCounts
