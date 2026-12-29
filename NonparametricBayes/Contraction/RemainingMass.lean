/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Residual
public import NonparametricBayes.Contraction.KLEvidence
public import NonparametricBayes.Contraction.FullEvidence

/-! # Removing residual prior mass under two distinct information conditions
GV (2017), Theorem 8.20, p. 207 and Theorem 8.11, pp. 200–202.
The information scale may tend to zero, stay bounded, or diverge.
The residual set is allowed to be nonmeasurable.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {ι : Type*} {l : Filter ι} {X Θ : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    {A W : ∀ i, Set (Θ i)} {δ : ι → ℝ≥0∞} {t : ι → ℝ}

/-- KL-only criterion. The relative mass is little-o of exp(−Dᵢ tᵢ)
with Dᵢ diverging. A constant extra exponent handles small tᵢ. -/
theorem rejects_of_kl_ratio (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (hδ : Tendsto δ l (𝓝 0)) {D : ι → ℝ} (hd : Tendsto D l atTop)
    (h : ∀ᶠ i in l, 0 ≤ t i ∧ MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      (∀ θ ∈ W i, FiniteKL (P i) (K i θ) ∧ (kl (P i) (K i θ)).toReal ≤ t i) ∧
      π i (A i) ≤ ENNReal.ofReal (Real.exp (-(D i*t i))) * π i (W i) * δ i) :
    Rejects l P R A := by
  let z := fun i => ENNReal.ofReal (Real.exp (-(D i*t i))) * π i (W i)
  refine rejects_of_relative_mass hR (Z := fun i x => ∫⁻ θ, ratio (P i) (K i) x θ ∂π i)
    (fun i => (measurable_ratio _ _).lintegral_prod_right)
      (fun i => withDensity_lintegral_ratio_le_bind _ _ _)
    (z := z) hδ ?_ ?_
  · filter_upwards [h] with i hi
    exact ⟨⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hi.2.2.1.ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩,hi.2.2.2.2⟩
  intro L hL
  refine ⟨L,?_⟩
  filter_upwards [h,hd.eventually (eventually_ge_atTop L)] with i hi hdi
  obtain ⟨ht,hW,_,hm,_⟩ := hi
  have hp : 0 < L := by linarith
  have hf : 0 < L+D i*t i := by nlinarith
  unfold z
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← neg_add]
  apply (measure_lintegral_lt_le_of_kl (measurable_ratio _ _) hW (fun θ _ => ratio_ae _ _ θ) hf
      hm).trans
  rw [← ENNReal.ofReal_div_of_pos hf]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ hf hp]
  nlinarith

/-- A centered k-moment criterion, allowing the order k to vary with
the experiment. The relative mass is little-o of exp(−2tᵢ). -/
theorem rejects_of_moment_ratio (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (hδ : Tendsto δ l (𝓝 0)) {k : ι → ℝ}
    (h : ∀ᶠ i in l, 0 ≤ t i ∧ 1 ≤ k i ∧ MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      (∀ θ ∈ W i, ∃ hf : FiniteKL (P i) (K i θ), (kl (P i) (K i θ)).toReal ≤ t i ∧
        centeredLogMoment (P i) (K i θ) (k i) hf ≤ ENNReal.ofReal ((Real.sqrt (t i)) ^ k i)) ∧
      π i (A i) ≤ ENNReal.ofReal (Real.exp (-(2*t i))) * π i (W i) * δ i) :
    Rejects l P R A := by
  let z := fun i => ENNReal.ofReal (Real.exp (-(2*t i))) * π i (W i)
  refine rejects_of_relative_mass hR (Z := fun i x => ∫⁻ θ, ratio (P i) (K i) x θ ∂π i)
    (fun i => (measurable_ratio _ _).lintegral_prod_right)
      (fun i => withDensity_lintegral_ratio_le_bind _ _ _)
    (z := z) hδ ?_ ?_
  · filter_upwards [h] with i hi
    exact ⟨⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hi.2.2.2.1.ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩,hi.2.2.2.2.2⟩
  intro L hL
  refine ⟨L^2,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨ht,hk,hW,_,hm,_⟩ := hi
  have hp : 0 < L := by linarith
  have hf : 0 < t i+L^2 := by positivity
  unfold z
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -(L^2) + -(2*t i) = -(t i+(t i+L^2)) by ring]
  apply (measure_lintegral_lt_le_of_moment (measurable_ratio _ _) hW (fun θ _ => ratio_ae _ _ θ) hf
      hk hm).trans
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hf _),
    ← Real.div_rpow (Real.sqrt_nonneg _) hf.le]
  apply ENNReal.ofReal_le_ofReal
  have hh : Real.sqrt (t i) / (t i+L^2) ≤ 1/L := by
    rw [div_le_div_iff₀ hf hp]
    nlinarith [Real.sq_sqrt ht, sq_nonneg (Real.sqrt (t i)-L)]
  have hu := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < 1/L)
    ((div_le_one hp).mpr hL) hk
  rw [Real.rpow_one] at hu
  exact (Real.rpow_le_rpow (by positivity) hh (by linarith)).trans hu

end NonparametricBayes
