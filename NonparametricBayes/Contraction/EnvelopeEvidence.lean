/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.EnvelopeLevel
public import NonparametricBayes.Contraction.FullExponential
public import NonparametricBayes.Testing.IID

/-! # Evidence under a likelihood envelope
GV (2017), Problem 8.8, p. 230. The inverse-level estimate alone
suffices. No additional log-plus term or separate finite envelope
expectation is needed for this implication.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem envelope_moment_le (ha : P ≪ Q) {m : X → ℝ≥0∞}
    (hm : ∀ᵐ x ∂P, P.rnDeriv Q x ≤ m x) {w : ℝ} (hw : 0 ≤ w)
    (h : 16 * (1 + envelopeLevel P m (hellingerSq P Q)) * hellingerSq P Q ≤ ENNReal.ofReal w) :
    (∫⁻ x, ENNReal.ofReal (exp (1 * llr P Q x)) ∂P) ≤ ENNReal.ofReal (exp w) := by
  by_cases hz : hellingerSq P Q = 0
  · have he := eq_of_hellingerSq_zero hz
    subst Q
    refine le_trans (le_of_eq (lintegral_congr_ae (g := fun _ => (1:ℝ≥0∞)) ?_)) ?_
    · filter_upwards [llr_self P] with x hx
      simp [hx]
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hw)
  let L := envelopeLevel P m (hellingerSq P Q)
  have ht : L ≠ ∞ := by
    intro he
    change 16 * (1 + L) * hellingerSq P Q ≤ _ at h
    rw [he,add_top, ENNReal.mul_top (by norm_num : (16:ℝ≥0∞) ≠ 0),ENNReal.top_mul hz] at h
    exact ENNReal.ofReal_ne_top (top_unique h)
  let u := 1 + L.toReal
  let r := (hellingerSq P Q).toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hu : 1 ≤ u := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hp : 0 < u := by linarith
  have hdist : ENNReal.ofReal r = hellingerSq P Q :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two P Q))
  have hu' : ENNReal.ofReal u = 1+L := by
    unfold u
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
      ENNReal.ofReal_one,ENNReal.ofReal_toReal ht]
  have hlevel : L < ENNReal.ofReal u := by
    rw [← ENNReal.ofReal_toReal ht,ENNReal.ofReal_lt_ofReal_iff hp]
    unfold u
    linarith
  have hs : 16*u*r ≤ w := by
    apply (ENNReal.ofReal_le_ofReal_iff hw).mp
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16),
      hu',hdist,ENNReal.ofReal_ofNat]
    exact h
  have hk := tailPower_le_ofReal_mul_of_envelope ha hm hp hlevel
  have hk' : tailPower P Q (4+u) 1 ≤ ENNReal.ofReal (u*r) := by
    rw [ENNReal.ofReal_mul hp.le,hdist]
    exact hk
  refine (absolutelyContinuous_and_lintegral_le_of_power_tail (by linarith : 1 < 4+u) zero_lt_one
      le_rfl hr
    (mul_nonneg hp.le hr) hdist.ge hk').2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  rw [inv_one]
  linarith [mul_le_mul_of_nonneg_right (klUpperCoeff_add_two_le_add hp.le) hr,
    mul_le_mul_of_nonneg_right hu hr]

/-- The envelope can even vary with the parameter. Use W = univ and a
probability prior for the threshold exp(−2nε²) of (8.59). -/
theorem evidence_envelope_le {n : ℕ} [MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {prior : Measure Θ} [IsFiniteMeasure prior] {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    {W : Set Θ} (hW : MeasurableSet W) (hw : prior W ≠ 0)
    (hK : ∀ θ ∈ W, K θ = sampleLaw (q θ) n) {ε : ℝ}
    (m : Θ → X → ℝ≥0∞) (ha : ∀ θ ∈ W, P ≪ q θ)
    (hm : ∀ θ ∈ W, ∀ᵐ x ∂P, P.rnDeriv (q θ) x ≤ m θ x)
    (hh : ∀ θ ∈ W, 16 * (1 + envelopeLevel P (m θ) (hellingerSq P (q θ))) *
      hellingerSq P (q θ) ≤ ENNReal.ofReal (ε^2)) :
    sampleLaw P n {x | (∫⁻ θ, ratio (sampleLaw P n) K x θ ∂prior) ≤
      ENNReal.ofReal (Real.exp (-(2*n*ε^2))) * prior W} ≤
      ENNReal.ofReal (Real.exp (-(n*ε^2))) := by
  have h := evidence_full_exp_product_le (P := fun _ : Fin n => P) (K := K)
    (fun θ _ => q θ) hW hw hK zero_lt_one (z := fun _ => ε^2)
    (fun θ hθ _ => ⟨ha θ hθ,envelope_moment_le (ha θ hθ) (hm θ hθ)
      (sq_nonneg ε) (hh θ hθ)⟩) (2*n*ε^2)
  rw [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show (n:ℝ)*ε^2 - 1*(2*n*ε^2) = -(n*ε^2) by ring] at h
  exact h

end NonparametricBayes
