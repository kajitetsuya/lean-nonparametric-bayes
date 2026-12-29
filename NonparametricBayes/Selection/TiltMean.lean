/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.HierarchyPrices
public import NonparametricBayes.Selection.PosteriorSlices

/-! # Expected loss and oracle bounds for a posterior mean
Han, arXiv:1704.07513v3, Theorem 2.3, PDF pp. 7–8. One witness can serve all levels.
Each level has its own sieve. The same cover can be built from
a countable family of models and local likelihood tests.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {P : Measure X}
    [IsProbabilityMeasure P] {K : Kernel Θ X} [IsMarkovKernel K] {π : Measure Θ}
    [IsProbabilityMeasure π] {R : Kernel X Θ} [IsMarkovKernel R]
    {W : Set Θ} {B T u : ℝ}

def stepCost (T : ℝ) (k : ℕ) := T*((k:ℝ)+1)

theorem layerDecay_eq_layerDecay_pow (T : ℝ) (k : ℕ) :
    layerDecay (stepCost T k) = layerDecay T^(k+1) := by
  rw [layerDecay_pow,layerDecay,stepCost]
  push_cast
  rw [neg_mul]

omit [IsProbabilityMeasure P] [IsMarkovKernel K] [IsProbabilityMeasure π] in
theorem tiltWitness_stepCost (hw : MeasurableSet W) (hm : layerDecay T ≤ π W) (ht : 0 ≤ T)
    (hg : ∀ θ ∈ W, ∃ r : ℝ, 0 < r ∧ T ≤ r*B ∧ LogTilt P (K θ) r (r*B-T))
    (k : ℕ) : TiltWitness P K π W (stepCost B k) (stepCost T k) := by
  refine ⟨hw,le_trans ?_ hm,?_⟩
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
      (le_mul_of_one_le_right ht (by simp))))
  intro θ hθ
  obtain ⟨r,hr,he,ha,hb⟩ := hg θ hθ
  refine ⟨r,hr,ha,hb.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))⟩
  unfold stepCost
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) k)]

theorem IsPosterior.tilt_loss_le (hR : IsPosterior π K R) {D : Θ → ℝ} (hd : Measurable D)
    (hu : 0 < u) (ht : 1 ≤ T) (hw : MeasurableSet W) (hm : layerDecay T ≤ π W)
    (hg : ∀ θ ∈ W, ∃ r : ℝ, 0 < r ∧ T ≤ r*B ∧ LogTilt P (K θ) r (r*B-T))
    (S : ℕ → Set Θ)
    (hs : ∀ k, π (S k)ᶜ ≤ layerDecay (stepCost B k+2*stepCost T k))
    (hc : ∀ k, Testable P K (lossSlice D u k ∩ S k) (layerDecay (stepCost T k))
      (2*layerDecay (stepCost B k+2*stepCost T k))) :
    (∫⁻ x, ∫⁻ θ, ENNReal.ofReal (D θ) ∂R x ∂P) ≤
      ENNReal.ofReal u * (1 + 5*(2*layerDecay T)) := by
  refine geometric_posterior_loss_le hu hd ht fun k => ?_
  have ha : MeasurableSet (lossSlice D u k) := measurableSet_lt measurable_const hd
  refine (hR.lintegral_measure_le_add_layerDecay ha (tiltWitness_stepCost hw hm (by linarith) hg k)
      (hs k) (hc k)).trans_eq ?_
  rw [layerDecay_eq_layerDecay_pow];ring

theorem IsPosterior.tilt_mean_le (hR : IsPosterior π K R)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {s : Set E} {g : E → ℝ} {f : Θ → E} (hd : Measurable (g ∘ f))
    (hv : ConvexOn ℝ s g) (hgc : ContinuousOn g s) (hsc : IsClosed s)
    (hn : ∀ y ∈ s, 0 ≤ g y)
    (hi : ∀ᵐ x ∂P, (∀ᵐ θ ∂R x, f θ ∈ s) ∧ Integrable f (R x) ∧ Integrable (g ∘ f) (R x))
    (hu : 0 < u) (ht : 1 ≤ T) (hw : MeasurableSet W) (hm : layerDecay T ≤ π W)
    (hg : ∀ θ ∈ W, ∃ r : ℝ, 0 < r ∧ T ≤ r*B ∧ LogTilt P (K θ) r (r*B-T))
    (S : ℕ → Set Θ)
    (hs : ∀ k, π (S k)ᶜ ≤ layerDecay (stepCost B k+2*stepCost T k))
    (hc : ∀ k, Testable P K (lossSlice (g ∘ f) u k ∩ S k) (layerDecay (stepCost T k))
      (2*layerDecay (stepCost B k+2*stepCost T k))) :
    (∫⁻ x, ENNReal.ofReal (g (∫ θ, f θ ∂R x)) ∂P) ≤
      ENNReal.ofReal u * (1 + 5*(2*layerDecay T)) :=
  (posterior_mean_jensen_le hv hgc hsc hn hi).trans (hR.tilt_loss_le hd hu ht hw hm hg S hs hc)

end NonparametricBayes
