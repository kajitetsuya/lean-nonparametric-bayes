/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.FullEvidence
public import NonparametricBayes.Contraction.KLEvidence
public import NonparametricBayes.Testing.IID

/-! # Iid evidence with the full witness mass
GV (2017), Lemma 6.26, p. 143 and Lemma 8.10, p. 200 for k=2.
The observation model need only be iid within the witness.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsFiniteMeasure π]
    {n : ℕ} [MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K] {W : Set Θ}

/-- Exact failure bound 1/D using only the first log moment. -/
theorem evidence_iid_kl (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hW : MeasurableSet W) (hK : ∀ θ ∈ W, K θ = sampleLaw (q θ) n)
    {ε D : ℝ} (he : 1 ≤ n*ε) (hd : 0 < D)
    (hm : ∀ θ ∈ W, FiniteKL P (q θ) ∧ (kl P (q θ)).toReal ≤ ε) :
    sampleLaw P n {x | (∫⁻ θ, ratio (sampleLaw P n) K x θ ∂π) <
        ENNReal.ofReal (Real.exp (-(2*D*(n*ε)))) * π W} ≤ ENNReal.ofReal (1/D) := by
  have hp : 0 < n*ε := zero_lt_one.trans_le he
  have hh (θ) (hθ : θ ∈ W) : FiniteKL (sampleLaw P n) (K θ) ∧
      (kl (sampleLaw P n) (K θ)).toReal ≤ n*ε := by
    obtain ⟨hf,hu⟩ := hm θ hθ
    rw [hK θ hθ]
    refine ⟨finiteKL_pi (fun _ => hf),?_⟩
    unfold sampleLaw
    rw [kl_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)
  have ht : 0 < 2*D*(n*ε) := by positivity
  apply (measure_lintegral_lt_le_of_kl (measurable_ratio _ _) hW (fun θ _ => ratio_ae _ _ θ) ht
      hh).trans
  rw [← ENNReal.ofReal_div_of_pos ht]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ ht hd]
  nlinarith [mul_le_mul_of_nonneg_right he hd.le]

/-- The second-moment case with constant one. Here w is the squared
radius. Thus 1/(D² n w) equals the inverse square of D √n √w. -/
theorem evidence_iid_variance_le (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    (hW : MeasurableSet W) (hK : ∀ θ ∈ W, K θ = sampleLaw (q θ) n)
    {w D : ℝ} (hw : 0 ≤ w) (ht : 0 < n*w) (hd : 0 < D)
    (hm : ∀ θ ∈ W, InKLRegion P (q θ) (ENNReal.ofReal w) (ENNReal.ofReal w)) :
    sampleLaw P n {x | (∫⁻ θ, ratio (sampleLaw P n) K x θ ∂π) <
        ENNReal.ofReal (Real.exp (-((1+D)*(n*w)))) * π W} ≤
      ENNReal.ofReal (1/(D^2 * (n*w))) := by
  have hh (θ) (hθ : θ ∈ W) : ∃ hf : FiniteKL (sampleLaw P n) (K θ),
      (kl (sampleLaw P n) (K θ)).toReal ≤ n*w ∧
      centeredLogMoment (sampleLaw P n) (K θ) 2 hf ≤ ENNReal.ofReal (n*w) := by
    have hi := exists_iid_information hw n (hm θ hθ)
    unfold centeredLogMoment at hi ⊢
    rw [hK θ hθ]
    exact hi
  have hδ := mul_pos hd ht
  rw [show (1+D)*(n*w) = n*w + D*(n*w) by ring]
  apply (measure_lintegral_lt_le_of_moment (measurable_ratio _ _) hW (fun θ _ => ratio_ae _ _ θ)
    hδ (by norm_num : (1:ℝ) ≤ 2) hh).trans_eq
  rw [Real.rpow_two, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hδ)]
  congr 1
  field_simp

end NonparametricBayes
