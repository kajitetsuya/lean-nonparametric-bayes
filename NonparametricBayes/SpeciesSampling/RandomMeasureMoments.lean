/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.PartitionLaw
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Laws of random probability measures are determined by moments of integrals
Two laws on a space of probability measures are equal if the integrals of every bounded nonnegative measurable function have the same moments. Every measurable space is allowed. GV (2017), Section 14.4, uses the Cauchy–Stieltjes transform for this purpose.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Nat
namespace NonparametricBayes.RandomMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The characteristic function of a bounded variable is a series in the moments. -/
theorem hasSum_charFun (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) :
    HasSum (fun n : ℕ => (I^n/(n ! : ℂ))*((∫ ω, X ω^n ∂μ : ℝ) : ℂ)) (∫ ω, cexp (X ω*I) ∂μ) := by
  let F (n : ℕ) (ω : Ω) : ℂ := (I^n/(n ! : ℂ))*((X ω^n : ℝ) : ℂ)
  have hn (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ B^n/(n ! : ℝ) := by
    have h : ‖F n ω‖ = |X ω|^n/(n ! : ℝ) := by
      simp only [F,norm_mul,norm_div,norm_pow,norm_I,one_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
      ring
    rw [h]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB ω) n) (by positivity)
  have hm (n : ℕ) : Measurable (F n) := measurable_const.mul (Complex.measurable_ofReal.comp (hX.pow_const n))
  have hi (n : ℕ) : Integrable (F n) μ := Integrable.of_bound (hm n).aestronglyMeasurable _ (ae_of_all _ (hn n))
  have hs : Summable fun n => ∫ ω, ‖F n ω‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun ω => norm_nonneg _) (fun n => ?_) (Real.summable_pow_div_factorial B)
    refine (integral_mono (hi n).norm (integrable_const _) (hn n)).trans_eq ?_
    simp
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have h₁ (ω : Ω) : ∑' n, F n ω = cexp (X ω*I) := by
    rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun n => ?_
    simp only [F]
    rw [mul_pow]
    push_cast
    ring
  simp only [h₁] at h
  convert h using 2 with n
  simp only [F]
  rw [integral_const_mul,integral_complex_ofReal]

/-- Bounded variables with equal moments have equal characteristic functions. -/
theorem charFun_eq_of_moments {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X) (hY : Measurable Y) {B : ℝ} (hx : ∀ ω, |X ω| ≤ B) (hy : ∀ ω, |Y ω| ≤ B) (h : ∀ n : ℕ, ∫ ω, X ω^n ∂μ = ∫ ω, Y ω^n ∂ν) :
    ∫ ω, cexp (X ω*I) ∂μ = ∫ ω, cexp (Y ω*I) ∂ν := by
  have h₁ := hasSum_charFun μ hX hx
  simp only [h] at h₁
  exact h₁.unique (hasSum_charFun ν hY hy)

variable {S : Type*} [MeasurableSpace S]

/-- The integral of a nonnegative function as a function of the probability measure. -/
def total (h : S → ℝ≥0∞) (P : ProbabilityMeasure S) : ℝ≥0∞ := ∫⁻ x, h x ∂(P : Measure S)

theorem measurable_total {h : S → ℝ≥0∞} (hh : Measurable h) : Measurable (total h) := (Measure.measurable_lintegral hh).comp measurable_subtypeVal

theorem total_le {h : S → ℝ≥0∞} {B : ℝ≥0} (hB : ∀ x, h x ≤ B) (P : ProbabilityMeasure S) : total h P ≤ B := by
  refine (lintegral_mono hB).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one]

/-- The integral of a step function on a partition. -/
theorem toReal_total_eq_sum {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {f : S → J} (hf : Measurable f) {u : J → ℝ} (hu : ∀ j, 0 ≤ u j) (P : ProbabilityMeasure S) :
    (total (fun x => ENNReal.ofReal (u (f x))) P).toReal = ∑ j, u j*partitionVector f P j := by
  have hm : Measurable fun j => ENNReal.ofReal (u j) := Measurable.of_discrete
  have h : total (fun x => ENNReal.ofReal (u (f x))) P = ∑ j, ENNReal.ofReal (u j)*(P : Measure S) (f ⁻¹' {j}) := by
    unfold total
    rw [← lintegral_map (f := fun j => ENNReal.ofReal (u j)) hm hf,lintegral_fintype]
    exact Finset.sum_congr rfl fun j _ => by rw [Measure.map_apply hf (measurableSet_singleton j)]
  rw [h,ENNReal.toReal_sum fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hu j)]; rfl

/-- A law of a random probability measure is determined by the moments of the integrals of bounded nonnegative functions. -/
theorem law_ext_moments {μ ν : Measure (ProbabilityMeasure S)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ g : S → ℝ≥0∞, Measurable g → (∃ B : ℝ≥0, ∀ x, g x ≤ B) → ∀ n : ℕ, ∫⁻ P, total g P^n ∂μ = ∫⁻ P, total g P^n ∂ν) : μ = ν := by
  classical
  refine law_ext_partitions fun J _ _ _ f hf => ?_
  have hv := measurable_partitionVector hf
  have : IsProbabilityMeasure (μ.map (partitionVector f)) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map (partitionVector f)) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  let c : ℝ := ∑ j, |L (Pi.single j 1)|
  let u (j : J) : ℝ := L (Pi.single j 1)+c
  have hu (j : J) : 0 ≤ u j := by
    have h₁ : |L (Pi.single j 1)| ≤ c := Finset.single_le_sum (f := fun j => |L (Pi.single j 1)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have := neg_abs_le (L (Pi.single j 1))
    simp only [u]
    linarith
  let g (x : S) : ℝ≥0∞ := ENNReal.ofReal (u (f x))
  have hg : Measurable g := (Measurable.of_discrete (f := fun j => ENNReal.ofReal (u j))).comp hf
  let B : ℝ≥0 := ∑ j, (u j).toNNReal
  have hB (x : S) : g x ≤ B := ENNReal.coe_le_coe.mpr (Finset.single_le_sum (f := fun j => (u j).toNNReal) (fun _ _ => zero_le) (Finset.mem_univ (f x)))
  have h₁ (P : ProbabilityMeasure S) : L (partitionVector f P) = (total g P).toReal-c := by
    rw [toReal_total_eq_sum hf hu P]
    have h₂ : ∑ j, partitionVector f P j = 1 := by
      have h₃ := toReal_total_eq_sum hf (u := fun _ => 1) (fun _ => zero_le_one) P
      simpa [total] using h₃.symm
    have h₄ : L (partitionVector f P) = ∑ j, L (Pi.single j 1)*partitionVector f P j := by
      conv_lhs => rw [← Finset.univ_sum_single (partitionVector f P)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h₅ : (Pi.single j (partitionVector f P j) : J → ℝ) = partitionVector f P j • Pi.single j (1 : ℝ) := by
        rw [← Pi.single_smul,smul_eq_mul,mul_one]
      rw [h₅,map_smul,smul_eq_mul,mul_comm]
    simp only [u,add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [h₂,h₄]
    ring
  have hX : Measurable fun P => (total g P).toReal := (measurable_total hg).ennreal_toReal
  have hX₁ (P : ProbabilityMeasure S) : |(total g P).toReal| ≤ B := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_coe_of_le_coe (total_le hB P)
  have h₆ (ρ : Measure (ProbabilityMeasure S)) (n : ℕ) : ∫ P, (total g P).toReal^n ∂ρ = (∫⁻ P, total g P^n ∂ρ).toReal := by
    simp only [← ENNReal.toReal_pow]
    exact integral_toReal ((measurable_total hg).pow_const n).aemeasurable (ae_of_all _ fun P => ENNReal.pow_lt_top ((total_le hB P).trans_lt ENNReal.coe_lt_top))
  have h₇ := charFun_eq_of_moments (μ := μ) (ν := ν) hX hX hX₁ hX₁ fun n => by rw [h₆,h₆,h g hg ⟨B,hB⟩ n]
  have h₈ (ρ : Measure (ProbabilityMeasure S)) : charFunDual (ρ.map (partitionVector f)) L = (∫ P, cexp ((total g P).toReal*I) ∂ρ)*cexp (-c*I) := by
    have h₉ : Measurable fun v : J → ℝ => cexp (L v*I) := by fun_prop
    rw [charFunDual_apply,integral_map hv.aemeasurable h₉.aestronglyMeasurable,← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun P => ?_)
    simp only [h₁]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [h₈,h₈,h₇]

end NonparametricBayes.RandomMoments
