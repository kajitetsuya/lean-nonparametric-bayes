/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.RemainingMass

/-! # Residual moment bounds up to a fixed factor
GV (2017), Theorems 8.20 and 8.23, pp. 207–209. A constant in the
moment bound costs only a fixed extra evidence shift, leaving the
prior exponent unchanged even for bounded information.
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

theorem rejects_of_scaled_moment_ratio (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (hδ : Tendsto δ l (𝓝 0)) {k : ι → ℝ} {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ᶠ i in l, 0 ≤ t i ∧ 1 ≤ k i ∧ MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      (∀ θ ∈ W i, ∃ hf : FiniteKL (P i) (K i θ), (kl (P i) (K i θ)).toReal ≤ t i ∧
        centeredLogMoment (P i) (K i θ) (k i) hf ≤ ENNReal.ofReal (C * (Real.sqrt (t i)) ^ k i)) ∧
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
  refine ⟨(C*L)^2,?_⟩
  filter_upwards [h] with i hi
  obtain ⟨ht,hk,hW,_,hm,_⟩ := hi
  have hp : 0 < L := by linarith
  have hcp : 0 < C := by linarith
  have hf : 0 < t i+(C*L)^2 := by positivity
  unfold z
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -((C*L)^2) + -(2*t i) = -(t i+(t i+(C*L)^2)) by ring]
  apply (measure_lintegral_lt_le_of_moment (measurable_ratio _ _) hW (fun θ _ => ratio_ae _ _ θ) hf
      hk hm).trans
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hf _),
    mul_div_assoc, ← Real.div_rpow (Real.sqrt_nonneg _) hf.le]
  apply ENNReal.ofReal_le_ofReal
  have hh : Real.sqrt (t i) / (t i+(C*L)^2) ≤ 1/(C*L) := by
    rw [div_le_div_iff₀ hf (by positivity)]
    linarith [Real.sq_sqrt ht,sq_nonneg (Real.sqrt (t i)-C*L),sq_nonneg (C*L),ht]
  have hcl : 1 ≤ C*L := one_le_mul_of_one_le_of_one_le hC hL
  have hu := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < 1/(C*L))
    ((div_le_one (by positivity)).mpr hcl) hk
  rw [Real.rpow_one] at hu
  refine (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (by positivity) hh (by linarith)).trans hu) hcp.le).trans_eq ?_
  field_simp

end NonparametricBayes
