/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.GeneralDonsker
import NonparametricBayes.DirichletLimit.ExponentialSlice

/-! # Joint approximation of the normalized exponential bootstrap
GV (2017), Theorem 12.2, pp. 364–365. Truncate only the test error,
not the process, when the exponential total is far from its mean.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Real Filter
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace NonparametricBayes.OuterTest
open BridgeLimit
attribute [local instance] isProbabilityMeasure_exponentials

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {F : Set (X → ℝ)} {G : X → ℝ} {n m : ℕ}

def innovation := (expMeasure 1).map (fun t => t-1)

theorem measurePreserving_noise (n : ℕ) :
    MeasurePreserving (noise (n := n)) (exponentials n) (Measure.pi fun _ : Fin n => innovation) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hm : Measurable (fun y : ℝ => y-1) := by fun_prop
  unfold innovation exponentials
  rw [← Measure.pi_map_pi (fun _ => hm.aemeasurable)]
  exact ⟨by unfold noise;fun_prop,rfl⟩

theorem isProbabilityMeasure_innovation : IsProbabilityMeasure innovation := by
  have := isProbabilityMeasure_expMeasure one_pos
  exact (Measure.isProbabilityMeasure_map_iff (show AEMeasurable (fun t : ℝ => t-1) (expMeasure 1) by fun_prop)).mpr inferInstance

attribute [local instance] isProbabilityMeasure_innovation

theorem lorentzNorm_innovation_ne_top : lorentzNorm innovation 2 ≠ ⊤ := by
  have := isProbabilityMeasure_expMeasure one_pos
  simpa only [div_one,innovation] using lorentzNorm_map_div_sub_one_ne_top (expMeasure 1)
    one_ne_zero lorentzNorm_expMeasure_one_ne_top

theorem integral_innovation_eq_zero : ∫ y, y ∂innovation = 0 := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hi : Integrable (fun x => x) (expMeasure 1) := integrable_of_lorentzNorm_ne_top _ lorentzNorm_expMeasure_one_ne_top
  rw [innovation,integral_map (by fun_prop) continuous_id'.aestronglyMeasurable,
    integral_sub hi (integrable_const _),integral_id_expMeasure_one,integral_const,
    probReal_univ,one_smul,sub_self]

theorem integral_innovation_eq_one : ∫ y, y^2 ∂innovation = 1 := by
  rw [innovation,integral_map (by fun_prop) (continuous_pow 2).aestronglyMeasurable]
  simpa only [div_one] using integral_sub_one_sq_expMeasure_one

def exceptional (n : ℕ) := {y : Fin n → ℝ | 1/2 < |sampleMean (noise y)|}

theorem measurableSet_exceptional (n : ℕ) : MeasurableSet (exceptional n) := by
  refine measurableSet_lt measurable_const ?_
  unfold sampleMean noise
  fun_prop

theorem tendsto_measure_exponentials_exceptional :
    Tendsto (fun n => exponentials n (exceptional n)) atTop (𝓝 0) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have h := tendsto_measure_abs_mean_div_sub_one_gt (expMeasure 1) 1
    (by simpa only [div_one,innovation] using memLp_id_two_of_lorentzNorm_ne_top _
          lorentzNorm_innovation_ne_top)
    (by simpa only [div_one,innovation] using integral_innovation_eq_zero)
      (by norm_num : (0:ℝ) < 1/2)
  simp only [div_one] at h
  exact h

def weightedCost (P : Measure X) (H : Set (X → ℝ)) (D : (ℕ → X) → ℝ≥0∞)
    (n : ℕ) (z : (ℕ → X) × (Fin n → ℝ)) : ℝ≥0∞ :=
  (ENNReal.ofReal √n)⁻¹ * covered P innovation H n ((fun i => z.1 i),noise z.2) +
    ENNReal.ofReal |(√(n:ℝ))⁻¹ * ∑ i, noise z.2 i| * (D z.1+D z.1)

def budgetError (P : Measure X) (H : Set (X → ℝ)) (D : (ℕ → X) → ℝ≥0∞)
    (n : ℕ) (z : (ℕ → X) × (Fin n → ℝ)) :=
  if z.2 ∈ exceptional n then (2:ℝ) else clipped 2 (2*weightedCost P H D n z)

theorem weightedCost_measurable (P : Measure X) (H : Set (X → ℝ))
    {D : (ℕ → X) → ℝ≥0∞} (hD : Measurable D) (n : ℕ) :
    Measurable (weightedCost P H D n) := by
  have hc : Measurable (covered P innovation H n) := measurable_measurableCover _ _
  have hn : Measurable (noise (n := n)) := (measurePreserving_noise n).measurable
  unfold weightedCost
  fun_prop

theorem budgetError_measurable (P : Measure X) (H : Set (X → ℝ))
    {D : (ℕ → X) → ℝ≥0∞} (hD : Measurable D) (n : ℕ) :
    Measurable (budgetError P H D n) :=
  Measurable.ite (measurable_snd (measurableSet_exceptional _)) measurable_const
    ((clipped_measurable _).comp (measurable_const.mul (weightedCost_measurable P H hD n)))

theorem abs_budgetError_le_two (P : Measure X) (H : Set (X → ℝ)) (D : (ℕ → X) → ℝ≥0∞)
    (n : ℕ) (z : (ℕ → X) × (Fin n → ℝ)) : |budgetError P H D n z| ≤ 2 := by
  unfold budgetError
  split
  · norm_num
  rw [abs_of_nonneg (clipped_nonneg _ _)]
  simpa using clipped_le 2 (2*weightedCost P H D n z)

theorem lintegral_exponentials_le_guardCost (P : Measure X) (H : Set (X → ℝ)) (D : (ℕ → X) → ℝ≥0∞)
    (n : ℕ) (x : ℕ → X) :
    (∫⁻ y, weightedCost P H D n (x,y) ∂exponentials n) ≤
      guardCost P innovation H n x + 2*(D x+D x) := by
  let B := fun w : Fin n → ℝ => covered P innovation H n ((fun i => x i),w)
  have hb : Measurable B := (measurable_measurableCover _ _).comp measurable_prodMk_left
  let A := fun w : Fin n → ℝ => ENNReal.ofReal |(√(n:ℝ))⁻¹*∑ i, w i|
  have ha : Measurable A := by unfold A;fun_prop
  let S := fun w : Fin n → ℝ => (ENNReal.ofReal √n)⁻¹*B w+A w*(D x+D x)
  have hm : Measurable (fun w => (ENNReal.ofReal √n)⁻¹*B w) := measurable_const.mul hb
  have hs : Measurable S := hm.add (ha.mul_const _)
  refine ((measurePreserving_noise n).lintegral_comp hs).trans_le ?_
  have h := lintegral_ofReal_abs_inv_sqrt_sum_le innovation
    (memLp_id_two_of_lorentzNorm_ne_top _ lorentzNorm_innovation_ne_top) integral_innovation_eq_zero
      n
  rw [integral_innovation_eq_one,ENNReal.ofReal_one,one_add_one_eq_two] at h
  unfold S
  rw [lintegral_add_left hm,lintegral_const_mul _ hb,lintegral_mul_const _ ha,
    guardCost,ENNReal.div_eq_inv_mul]
  exact add_le_add le_rfl (mul_le_mul_left h _)

theorem lintegral_exponentials_le (P : Measure X) (H : Set (X → ℝ))
    (D : (ℕ → X) → ℝ≥0∞) (n : ℕ) (x : ℕ → X) :
    (∫⁻ y, ENNReal.ofReal (budgetError P H D n (x,y)) ∂exponentials n) ≤
      2*exponentials n (exceptional n)+2*(guardCost P innovation H n x+2*(D x+D x)) := by
  let A := (exceptional n).indicator (fun _ => (2:ℝ≥0∞))
  have hm : Measurable A := measurable_const.indicator (measurableSet_exceptional _)
  calc
    _ ≤ ∫⁻ y, A y + 2*weightedCost P H D n (x,y) ∂exponentials n := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ exceptional n
      · simp only [budgetError,hy,↓reduceIte,A,indicator_of_mem,ENNReal.ofReal_ofNat]
        exact le_self_add
      simp only [budgetError,hy,↓reduceIte,clipped_eq]
      exact (min_le_left _ _).trans le_add_self
    _ ≤ _ := by
      rw [lintegral_add_left hm,lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
      have he : ∫⁻ y, A y ∂exponentials n = 2*exponentials n (exceptional n) :=
        lintegral_indicator_const (measurableSet_exceptional _) _
      rw [he]
      exact add_le_add le_rfl (mul_le_mul_right (lintegral_exponentials_le_guardCost P H D n x) _)

end NonparametricBayes.OuterTest
end
