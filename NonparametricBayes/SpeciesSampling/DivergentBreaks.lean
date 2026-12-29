/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.IndependentStick
public import NonparametricBayes.DirichletLimit.MixtureRisk
public import Mathlib.Analysis.PSeries

/-! # Nonidentical sticks with divergent mean allocations
For GV (2017), Lemma 3.4, p. 31 and Theorem 14.33, pp. 465–466.
Both the shape parameters and the break distributions may vary.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
namespace NonparametricBayes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ℕ → Ω → ℝ}

/-- Independence and divergence of the sum of the expected breaks are
sufficient. A break with residual expectation zero is handled separately. -/
theorem ae_hasSum_stickWeight_of_divergence (hm : ∀ i, Measurable (V i)) (hi : iIndepFun V P)
    (hv : ∀ i, ∀ᵐ ω ∂P, V i ω ∈ Icc 0 1)
    (hd : Tendsto (fun n => ∑ i ∈ Finset.range n, ∫ ω, V i ω ∂P) atTop atTop) :
    ∀ᵐ ω ∂P, HasSum (stickWeight (fun i => V i ω)) 1 := by
  rw [independent_stick_exhaustion_iff hm hi hv]
  by_cases h : ∃ i, (∫ ω, 1 - V i ω ∂P) = 0
  · exact .inl h
  push Not at h
  right
  refine tendsto_atBot_mono ?_ (tendsto_neg_atTop_atBot.comp hd)
  intro n
  simp only [Function.comp_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hp : 0 < ∫ ω, 1 - V i ω ∂P := lt_of_le_of_ne
    (integral_nonneg_of_ae ((hv i).mono fun _ hw => sub_nonneg.mpr hw.2)) (h i).symm
  have ht : Integrable (V i) P := by
    apply Integrable.of_bound (hm i).aestronglyMeasurable 1
    filter_upwards [hv i] with ω hw
    rw [Real.norm_of_nonneg hw.1]
    exact hw.2
  apply (Real.log_le_sub_one_of_pos hp).trans
  rw [integral_sub (integrable_const _) ht]
  simp

theorem ae_hasSum_stickWeight_of_harmonic (hm : ∀ i, Measurable (V i)) (hi : iIndepFun V P)
    (hv : ∀ i, ∀ᵐ ω ∂P, V i ω ∈ Icc 0 1) {d : ℝ} (hd : 0 < d)
    (hl : ∀ i : ℕ, d / ((i : ℝ)+1) ≤ ∫ ω, V i ω ∂P) :
    ∀ᵐ ω ∂P, HasSum (stickWeight (fun i => V i ω)) 1 := by
  apply ae_hasSum_stickWeight_of_divergence hm hi hv
  apply tendsto_atTop_mono _ (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hd)
  intro n
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by simpa [div_eq_mul_inv] using hl i

omit [IsProbabilityMeasure P] in
theorem beta_break_mean_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {Y : Ω → ℝ} (hm : Measurable Y) (hl : P.map Y = betaMeasure a b) :
    (∫ ω, Y ω ∂P) = a / (a+b) := by
  have hh := integral_betaMeasure_eq_add (a := a.toNNReal) (b := b.toNNReal)
    (Real.toNNReal_pos.mpr ha) (Real.toNNReal_pos.mpr hb)
  rw [Real.coe_toNNReal _ ha.le, Real.coe_toNNReal _ hb.le] at hh
  rw [← integral_map (f := fun x : ℝ => x) hm.aemeasurable measurable_id.aestronglyMeasurable,
    hl, hh]

omit [IsProbabilityMeasure P] in
theorem beta_break_mem {a b : ℝ} {Y : Ω → ℝ} (hm : Measurable Y)
    (hl : P.map Y = betaMeasure a b) : ∀ᵐ ω ∂P, Y ω ∈ Icc 0 1 := by
  have hh : ∀ᵐ x ∂P.map Y, x ∈ Icc 0 1 := by rw [hl]; exact betaMeasure_support _ _
  exact ae_of_ae_map hm.aemeasurable hh

end NonparametricBayes
