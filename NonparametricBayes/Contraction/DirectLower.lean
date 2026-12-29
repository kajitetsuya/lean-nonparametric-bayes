/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.IndividualTail

/-! # Countability-free residual and lower contraction rates
GV (2017), Theorem 8.20(iii′) and Theorem 8.35, pp. 207 and 219.
Any supplied Markov disintegration suffices. Integrate the individual
change-of-measure inequality after transferring the observable.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {I : Type*} {L : Filter I} {X Θ : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    {A W : ∀ i, Set (Θ i)} {δ : I → ℝ≥0∞} {t k : I → ℝ}

theorem rejects_of_individual_moment_ratio (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (hδ : Tendsto δ L (𝓝 0))
    (h : ∀ᶠ i in L, 0 ≤ t i ∧ 1 ≤ k i ∧ MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      (∀ θ ∈ W i, ∃ hf : FiniteKL (P i) (K i θ), (kl (P i) (K i θ)).toReal ≤ t i ∧
        centeredLogMoment (P i) (K i θ) (k i) hf ≤ ENNReal.ofReal ((Real.sqrt (t i)) ^ k i)) ∧
      π i (A i) ≤ ENNReal.ofReal (Real.exp (-(2*t i))) * π i (W i) * δ i) :
    Rejects L P R A := by
  let B := fun i => toMeasurable (π i) (A i)
  have hb (i) : MeasurableSet (B i) := measurableSet_toMeasurable _ _
  refine Rejects.mono (rejects_of_mean hb ?_) (.of_forall fun _ => subset_toMeasurable _ _)
  refine tendsto_order.mpr ⟨fun u hu => (not_lt_of_ge bot_le hu).elim,?_⟩
  intro u hu
  have he : Tendsto (fun a : ℝ => ENNReal.ofReal (1/a)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
  obtain ⟨a,ha,h₁⟩ := ((eventually_ge_atTop (1:ℝ)).and (he.eventually (gt_mem_nhds hu))).exists
  have hp : 0 < a := by linarith
  have hh := ENNReal.Tendsto.mul (tendsto_const_nhds (x := ENNReal.ofReal (Real.exp (a^2))))
    (Or.inr ENNReal.zero_ne_top) hδ (Or.inr ENNReal.ofReal_ne_top)
  have h₂ := (tendsto_const_nhds (x := ENNReal.ofReal (1/a))).add hh
  rw [mul_zero,add_zero] at h₂
  filter_upwards [h,h₂.eventually (gt_mem_nhds h₁)] with i hi hi'
  obtain ⟨ht,hk,hw,hw',hm,hs⟩ := hi
  have hd : 0 < t i + a^2 := by positivity
  refine lt_of_le_of_lt ((hR i).risk_individual_le (hb i) hw hw'.ne'
    (z := ENNReal.ofReal (Real.exp (-(t i+(t i+a^2)))))
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top ?_ ?_) hi'
  · intro θ hθ
    obtain ⟨hf,hk',hv⟩ := hm θ hθ
    refine (measure_setOf_lt_le_centeredLogMoment hf hk' hd (by linarith : 0 < k i)).trans
      ((ENNReal.div_le_div_right hv _).trans ?_)
    rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hd _),
      ← Real.div_rpow (Real.sqrt_nonneg _) hd.le]
    apply ENNReal.ofReal_le_ofReal
    have h3 : Real.sqrt (t i) / (t i+a^2) ≤ 1/a := by
      rw [div_le_div_iff₀ hd hp]
      nlinarith [Real.sq_sqrt ht,sq_nonneg (Real.sqrt (t i)-a)]
    have h4 := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < 1/a)
      ((div_le_one hp).mpr ha) hk
    rw [Real.rpow_one] at h4
    exact (Real.rpow_le_rpow (by positivity) h3 (by linarith)).trans h4
  · unfold B
    rw [measure_toMeasurable]
    refine hs.trans_eq ?_
    rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,show -(t i+(t i+a^2)) + a^2 = -(2*t i) by ring]
    ring

theorem lowerRate_direct {loss : ∀ i, Θ i → ℝ≥0∞} {d : I → ℝ≥0∞}
    (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (hδ : Tendsto δ L (𝓝 0))
    (h : ∀ᶠ i in L, 0 ≤ t i ∧ 1 ≤ k i ∧ MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      (∀ θ ∈ W i, ∃ hf : FiniteKL (P i) (K i θ), (kl (P i) (K i θ)).toReal ≤ t i ∧
        centeredLogMoment (P i) (K i θ) (k i) hf ≤ ENNReal.ofReal ((Real.sqrt (t i)) ^ k i)) ∧
      π i {θ | loss i θ ≤ d i} ≤ ENNReal.ofReal (Real.exp (-(2*t i))) * π i (W i) * δ i) :
    LowerRate L P R loss d := lowerRate_of_fixed (rejects_of_individual_moment_ratio hR hδ h)

end NonparametricBayes
