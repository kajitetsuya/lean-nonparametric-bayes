/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.LossLevels
public import NonparametricBayes.Selection.TiltMean

/-! # Posterior oracle risk with polynomial dilation
Han, arXiv:1704.07513v3, Theorem 2.3 and (A.3), PDF pp. 8, 23–24. Geometric
probabilities suffice at thresholds u (k+1)^γ for any γ ≥ 1.
The constant is finite and independent of the comparator.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {R : Kernel X Θ} [IsMarkovKernel R]
    {D : Θ → ℝ} {u γ : ℝ}

def powerLevel (u γ : ℝ) (k : ℕ) := u*((k:ℝ)+1)^γ

theorem polynomial_levels_le (hu : 0 < u) (hg : 1 ≤ γ) (hd : Measurable D)
    {c : ℝ≥0∞} (hv : ∀ k, (∫⁻ x, R x {θ | powerLevel u γ k < D θ} ∂P) ≤
      c*layerDecay ((k:ℝ)+1)) :
    (∫⁻ x, ∫⁻ θ, ENNReal.ofReal (D θ) ∂R x ∂P) ≤
      ENNReal.ofReal u * (1 + c*profileCost γ) := by
  have ha (θ) : ∃ k, D θ ≤ powerLevel u γ k := by
    obtain ⟨k,hk⟩ := exists_nat_gt (D θ/u)
    refine ⟨k,((div_lt_iff₀ hu).mp hk).le.trans ?_⟩
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hu.le
    exact (le_add_of_nonneg_right zero_le_one).trans (by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by simp : 1 ≤ (k:ℝ)+1) hg)
  refine (posterior_levels_le ha hd hv).trans_eq ?_
  rw [mul_add,mul_one,profileCost,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  apply congrArg₂ (· + ·)
  · simp [powerLevel]
  apply tsum_congr
  intro k
  rw [powerLevel,Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+1 = k+2 by ring,
    ENNReal.ofReal_mul hu.le]
  ring

theorem IsPosterior.polynomial_loss_le {K : Kernel Θ X} [IsMarkovKernel K]
    {prior : Measure Θ} [IsProbabilityMeasure prior] (hR : IsPosterior prior K R)
    (hu : 0 < u) (hg : 1 ≤ γ) (hd : Measurable D)
    {B T : ℝ} (ht : 1 ≤ T) {W : Set Θ} (hw : MeasurableSet W)
    (hm : layerDecay T ≤ prior W)
    (ha : ∀ θ ∈ W, ∃ r : ℝ, 0 < r ∧ T ≤ r*B ∧ LogTilt P (K θ) r (r*B-T))
    (S : ℕ → Set Θ)
    (hs : ∀ k, prior (S k)ᶜ ≤ layerDecay (stepCost B k+2*stepCost T k))
    (hc : ∀ k, Testable P K ({θ | powerLevel u γ k < D θ} ∩ S k)
      (layerDecay (stepCost T k)) (2*layerDecay (stepCost B k+2*stepCost T k))) :
    (∫⁻ x, ∫⁻ θ, ENNReal.ofReal (D θ) ∂R x ∂P) ≤
      ENNReal.ofReal u * (1 + 5*profileCost γ) := by
  refine polynomial_levels_le hu hg hd fun k => ?_
  have h : MeasurableSet {θ | powerLevel u γ k < D θ} := measurableSet_lt measurable_const hd
  refine (hR.lintegral_measure_le_add_layerDecay h (tiltWitness_stepCost hw hm (by linarith) ha k)
      (hs k) (hc k)).trans ?_
  rw [show layerDecay (stepCost T k)+4*layerDecay (stepCost T k) =
      5*layerDecay (stepCost T k) by ring]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg
    (le_mul_of_one_le_left (by positivity) ht))))

end NonparametricBayes
