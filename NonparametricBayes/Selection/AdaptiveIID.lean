/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.AdaptiveCovers

/-! # An iid oracle witness with closed raw-moment constraints
GV (2017), (10.3), p. 273 and (B.2), p. 517. The second
moment in the printed neighborhood is uncentered. It pays
for the variance of the sum without a numerical loss.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {Θ X I Y : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem exists_adaptive_information {w : ℝ} (hw : 0 ≤ w) (n : ℕ)
    (hk : kl P Q ≤ ENNReal.ofReal w) (hv : logMoment P Q 2 ≤ ENNReal.ofReal w) :
    ∃ hf : FiniteKL (sampleLaw P n) (sampleLaw Q n),
      (kl (sampleLaw P n) (sampleLaw Q n)).toReal ≤ n*w ∧
      centeredLogMoment (sampleLaw P n) (sampleLaw Q n) 2 hf ≤ ENNReal.ofReal (n*w) := by
  have hp : FiniteKL P Q := hk.trans_lt ENNReal.ofReal_lt_top
  have hh : ∑ _i : Fin n, ENNReal.ofReal w = ENNReal.ofReal (n*w) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  have hb := fun _ : Fin n => hp
  refine ⟨finiteKL_pi (P := fun _ : Fin n => P) (Q := fun _ => Q) hb,?_,?_⟩
  · have he : kl (sampleLaw P n) (sampleLaw Q n) ≤ ENNReal.ofReal (n*w) := by
      rw [sampleLaw,sampleLaw,kl_eq_sum,← hh]
      exact Finset.sum_le_sum fun _ _ => hk
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hw))
  rw [centeredLogMoment_two_pi (P := fun _ : Fin n => P) (Q := fun _ => Q) hb,← hh]
  exact Finset.sum_le_sum fun _ _ => (centeredLogMoment_two_le hp).trans hv

variable [MeasurableSpace Θ] [Countable I] {n : ℕ} {q : Kernel Θ X} [IsMarkovKernel q]
    {prior : Measure Θ} [IsFiniteMeasure prior]
    {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X) Θ} [IsMarkovKernel R]
    [MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]

theorem IsPosterior.lintegral_sampleLaw_le_adaptiveRisk (hR : IsPosterior prior K R)
    (hK : ∀ θ, K θ = sampleLaw (q θ) n)
    {A W : Set Θ} (hA : MeasurableSet A) (hW : MeasurableSet W) (hw : 0 < prior W)
    {v r : ℝ} (hv : 0 ≤ v) (ht : 0 < n*v) (hr : 0 ≤ r)
    (hkl : ∀ θ ∈ W, kl P (q θ) ≤ ENNReal.ofReal v ∧ logMoment P (q θ) 2 ≤ ENNReal.ofReal v)
    {ν : I → Measure Θ} {B S : I → Set Θ}
    {d : Θ → ℝ} {e : Θ → Θ → ℝ} {u : Y → Θ → ℝ}
    {w m E T L ξ : I → ℝ}
    (h : ModelCovers (sampleLaw P n) K prior A W ν B S d e u w m E T L ξ (n*v) r) :
    (∫⁻ x, R x A ∂sampleLaw P n) ≤ adaptiveRisk (n*v) r (prior W) (∑' i, ν i (B i)) := by
  refine hR.risk_adaptive_le hA hW hw ht hr ?_ h.adaptiveLayers_modelBand
  intro θ hθ
  have he := exists_adaptive_information hv n (hkl θ hθ).1 (hkl θ hθ).2
  simpa only [centeredLogMoment,hK θ] using he

end NonparametricBayes
