/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ThresholdRisk
public import NonparametricBayes.Divergence.LogRegion
public import NonparametricBayes.Testing.Entropy

/-! # Higher-order risk with distinct evidence and testing radii
GV (2017), Theorem 8.9, pp. 197–198, and Lemma 8.10, p. 200.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem IsPosterior.risk_iid_higher_le {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {n : ℕ} [MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P : Measure X} [IsProbabilityMeasure P]
    {π : Measure Θ} [IsProbabilityMeasure π] {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X) Θ} [IsMarkovKernel R] (hR : IsPosterior π K R)
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    {A S W : Set Θ} (ha : MeasurableSet A) (hw : MeasurableSet W)
    (hK : ∀ θ ∈ W, K θ = sampleLaw (q θ) n)
    {r s C E k : ℝ} (hn : 0 < n) (hr : 0 < r) (hk : 2 ≤ k) (hc : 0 ≤ C) (hle : r^2 ≤ s)
    (hm : ENNReal.ofReal (Real.exp (-(C*(n*r^2)))) ≤ π W)
    (hkl : ∀ θ ∈ W, InLogRegion P (q θ) k (ENNReal.ofReal (r^2)) (ENNReal.ofReal (r^k)))
    (hs : π Sᶜ ≤ ENNReal.ofReal (Real.exp (-((C+3)*(n*r^2)))))
    (he : (C+3)*(n*s) ≤ E)
    (ht : HasTestCover (sampleLaw P n) K (A ∩ S) (n*s) E) :
    (∫⁻ x, R x A ∂sampleLaw P n) ≤
      ENNReal.ofReal (3*Real.exp (-(n*r^2)) + productMomentConstant k * (Real.sqrt n*r)^(-k)) := by
  have hh (θ) (hθ : θ ∈ W) : ∃ h : FiniteKL P (q θ), (kl P (q θ)).toReal ≤ r^2 ∧
      centeredLogMoment P (q θ) k h ≤ ENNReal.ofReal (r^k) := by
    obtain ⟨hu,hf,hv⟩ := hkl θ hθ
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu.le
    rw [ENNReal.toReal_ofReal (sq_nonneg r)] at h
    exact ⟨hf,h,hv.le⟩
  have hfail := evidence_iid_higher (π := π) q hw hK hn hk hr zero_lt_one hh
  have hw0 : π W ≠ 0 := ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hm)
  have hl := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
  have h₁ : (n:ℝ)*s + n*r^2 ≤ E := by
    nlinarith [mul_nonneg hc (show 0 ≤ (n:ℝ)*s by exact (by positivity : 0 ≤ (n:ℝ)*r^2).trans hl)]
  have h₂ : (C+3)*(n*r^2) ≤ E :=
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C+3)).trans he
  have hb := evidence_budget_le (t := n*r^2) hm
  rw [show C*(n*r^2)+n*r^2+n*r^2+n*r^2 = (C+3)*(n*r^2) by ring] at hb
  refine (hR.risk_at_threshold_le ha
    (mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hw0)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hfail
    ((add_le_add le_rfl hs).trans hb) (ht.testable h₁ h₂)).trans_eq ?_
  have hk' := productMomentConstant_pos k
  rw [one_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NonparametricBayes
