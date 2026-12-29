/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.FractionalRisk

/-! # A fractional update from the kernel likelihood ratio
GV (2017), (8.56) and corrected Theorem 8.43, pp. 227–228. The
fallback only enters on invalid normalizers. No prior mass on the
truth, mutual domination, or uniform support condition is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]

def fractionalUpdate (π : Measure Θ) [IsProbabilityMeasure π] (P : Measure X)
    [IsProbabilityMeasure P] (K : Kernel Θ X) [IsMarkovKernel K] (a : ℝ) :
    Kernel X Θ :=
  updateKernel π (poweredWeights (ratio P K) a)
    (measurable_poweredWeights (measurable_ratio P K) a) (Kernel.const X π)

instance isMarkovKernel_fractionalUpdate (π : Measure Θ) [IsProbabilityMeasure π] (P : Measure X)
    [IsProbabilityMeasure P] (K : Kernel Θ X) [IsMarkovKernel K] (a : ℝ) :
    IsMarkovKernel (fractionalUpdate π P K a) := by
  unfold fractionalUpdate
  infer_instance

theorem lintegral_fractionalUpdate_le {π : Measure Θ} [IsProbabilityMeasure π] {P : Measure X}
    [IsProbabilityMeasure P] (K : Kernel Θ X) [IsMarkovKernel K]
    {γ β : ℝ} (hγ : 0 ≤ γ) (hb : β ∈ Ioo (0:ℝ) 1)
    {W : Set Θ} (hW : MeasurableSet W) (hp : 0 < π W) (ε : ℝ)
    (h : ∀ θ ∈ W, kl P (K θ) < ENNReal.ofReal (ε^2)) :
    let a := (γ+β)/(γ+1)
    (∫⁻ x, ∫⁻ θ, negativeLogTransform (K θ) P β ∂fractionalUpdate π P K a x ∂P) ≤
      ENNReal.ofReal ((γ+1)*(a*ε^2-Real.log (π W).toReal)) :=
  fractional_posterior_loss_le (measurable_ratio P K) (q := fun θ => K θ) (ratio_ae P K)
    (Kernel.const X π) hγ hb hW hp (sq_nonneg _) (fun θ hθ => (h θ hθ).le)

end NonparametricBayes
