/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ArrayRemainder
public import NonparametricBayes.Contraction.ScaledRemainder

/-! # Every fixed positive moment coefficient for the array remainder
GV (2017), Theorem 8.23, p. 209. A direct neighborhood inclusion uses
a reciprocal moment constant. The probability conclusion allows any
finite nonnegative coefficient by shifting the evidence threshold.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {I : Type*} {L : Filter I} {J : I → Type*} [∀ i, Fintype (J i)]
    {X : ∀ i, J i → Type*} [∀ i j, MeasurableSpace (X i j)]
    {Θ : I → Type*} [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (∀ j, X i j)]
    {P : ∀ i j, Measure (X i j)} [∀ i j, IsProbabilityMeasure (P i j)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (∀ j, X i j)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (∀ j, X i j) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    {A W : ∀ i, Set (Θ i)} {δ : I → ℝ≥0∞}

theorem rejects_array_constant (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (q : ∀ i, Θ i → ∀ j, Measure (X i j)) [∀ i θ j, IsProbabilityMeasure (q i θ j)]
    {k D : ℝ} (hk : 2 ≤ k) {ε : I → ℝ} (hδ : Tendsto δ L (𝓝 0))
    (h : ∀ᶠ i in L, 0 < ε i ∧ 0 < Fintype.card (J i) ∧
      MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      (∀ θ ∈ W i, K i θ = Measure.pi (q i θ) ∧
        (∑ j, kl (P i j) (q i θ j)) ≤ ENNReal.ofReal (Fintype.card (J i)*(ε i)^2) ∧
        ∃ hf : ∀ j, FiniteKL (P i j) (q i θ j),
          (∑ j, centeredLogMoment (P i j) (q i θ j) k (hf j)) ≤
            ENNReal.ofReal (D*(Fintype.card (J i)*(ε i)^k))) ∧
      π i (A i) ≤ ENNReal.ofReal (Real.exp (-(2*(Fintype.card (J i)*(ε i)^2)))) *
        π i (W i) * δ i) :
    Rejects L (fun i => Measure.pi (P i)) R A := by
  let C := max 1 (productMomentConstant k * D)
  refine rejects_of_scaled_moment_ratio hR hδ (C := C) (le_max_left _ _) (W := W) (k := fun _ => k)
    (t := fun i => Fintype.card (J i)*(ε i)^2) ?_
  filter_upwards [h] with i hi
  obtain ⟨he,hn,hw,hp,hm,hA⟩ := hi
  refine ⟨by positivity,by linarith,hw,hp,fun θ hθ => ?_,hA⟩
  obtain ⟨heq,hu,hf,hv⟩ := hm θ hθ
  unfold centeredLogMoment
  rw [heq]
  have hn' : 0 < (Fintype.card (J i):ℝ) := by exact_mod_cast hn
  obtain ⟨ht,hk'⟩ := finiteKL_pi_and_toReal_kl_le (by positivity) hu
  refine ⟨ht,hk', (centeredLogMoment_pi_le hk hf).trans ?_⟩
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hv)).trans ?_
  have hC := productMomentConstant_pos k
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hC.le,
    Real.sqrt_mul hn'.le,Real.sqrt_sq he.le,← iid_moment_algebra_eq hn' he]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm _ D, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end NonparametricBayes
