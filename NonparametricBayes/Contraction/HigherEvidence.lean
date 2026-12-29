/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ProductMomentBound
public import NonparametricBayes.Contraction.IIDEvidence

/-! # The iid evidence bound for every real k ≥ 2
GV (2017), Lemma 8.10, p. 200 and equation (8.3), p. 197.
The coefficient equals one at order two. The full witness mass is
retained, including the zero-mass case.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem iid_moment_algebra_eq {n ε : ℝ} (hn : 0 < n) (he : 0 < ε) (p : ℝ) :
    n^(p/2-1) * (n * ε^p) = (Real.sqrt n * ε)^p := by
  rw [Real.mul_rpow (Real.sqrt_nonneg _) he.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le,
    Real.rpow_sub_one hn.ne', ← mul_assoc, div_mul_cancel₀ _ hn.ne',
    show (1/(2:ℝ))*p = p/2 by ring]

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} {p ε : ℝ}

theorem exists_toReal_kl_le_sq_and_centeredLogMoment_le (hn : 0 < n) (hp : 2 ≤ p) (he : 0 < ε)
    (hf : FiniteKL P Q) (hk : (kl P Q).toReal ≤ ε^2)
    (hv : centeredLogMoment P Q p hf ≤ ENNReal.ofReal (ε^p)) :
    ∃ h : FiniteKL (sampleLaw P n) (sampleLaw Q n),
      (kl (sampleLaw P n) (sampleLaw Q n)).toReal ≤ n*ε^2 ∧
      centeredLogMoment (sampleLaw P n) (sampleLaw Q n) p h ≤
        ENNReal.ofReal (productMomentConstant p) * ENNReal.ofReal ((Real.sqrt n * ε)^p) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh := fun _ : Fin n => hf
  refine ⟨finiteKL_pi (P := fun _ : Fin n => P) (Q := fun _ => Q) hh,?_,?_⟩
  · unfold sampleLaw
    rw [kl_eq_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_natCast]
    exact mul_le_mul_of_nonneg_left hk hn'.le
  refine (centeredLogMoment_pi_le (P := fun _ : Fin n => P) (Q := fun _ => Q) hp hh).trans ?_
  unfold centeredLogMoment at hv ⊢
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply mul_le_mul' le_rfl
  apply (mul_le_mul' le_rfl (mul_le_mul' le_rfl hv)).trans_eq
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn'.le,
    ← ENNReal.ofReal_mul (by positivity), iid_moment_algebra_eq hn' he]

/-- Full-mass lower tail, with no positivity requirement on the witness. -/
theorem evidence_iid_higher_weights_le
    {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    {W : Set Θ} (hW : MeasurableSet W) (hK : ∀ θ ∈ W, K θ = sampleLaw (q θ) n)
    {w : (Fin n → X) → Θ → ℝ≥0∞} (hw : Measurable (Function.uncurry w))
    (hV : ∀ θ ∈ W, (fun x => w x θ) =ᵐ[sampleLaw P n] (K θ).rnDeriv (sampleLaw P n))
    (hn : 0 < n) (hp : 2 ≤ p) (he : 0 < ε) {D : ℝ} (hd : 0 < D)
    (hm : ∀ θ ∈ W, ∃ hf : FiniteKL P (q θ), (kl P (q θ)).toReal ≤ ε^2 ∧
      centeredLogMoment P (q θ) p hf ≤ ENNReal.ofReal (ε^p)) :
    sampleLaw P n {x | (∫⁻ θ, w x θ ∂π) <
        ENNReal.ofReal (Real.exp (-((1+D)*(n*ε^2)))) * π W} ≤
      ENNReal.ofReal (productMomentConstant p * (D * Real.sqrt n * ε)^(-p)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh (θ) (hθ : θ ∈ W) : ∃ hf : FiniteKL (sampleLaw P n) (K θ),
      (kl (sampleLaw P n) (K θ)).toReal ≤ n*ε^2 ∧
      centeredLogMoment (sampleLaw P n) (K θ) p hf ≤
        ENNReal.ofReal (productMomentConstant p) * ENNReal.ofReal ((Real.sqrt n * ε)^p) := by
    obtain ⟨hf,hk,hv⟩ := hm θ hθ
    have hi := exists_toReal_kl_le_sq_and_centeredLogMoment_le hn hp he hf hk hv
    unfold centeredLogMoment at hi ⊢
    rw [hK θ hθ]
    exact hi
  have ht : 0 < D*(n*ε^2) := by positivity
  rw [show (1+D)*(n*ε^2) = n*ε^2 + D*(n*ε^2) by ring]
  apply (measure_lintegral_lt_le_of_moment hw hW hV
    ht (by linarith : 1 ≤ p) hh).trans_eq
  rw [← ENNReal.ofReal_mul (productMomentConstant_pos p).le,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht p), mul_div_assoc,
    ← Real.div_rpow (by positivity) ht.le, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity)]
  have hrat : Real.sqrt n * ε / (D*(n*ε^2)) = (D * Real.sqrt n * ε)⁻¹ := by
    field_simp
    exact Real.sq_sqrt hn'.le
  rw [hrat]

/-- Specialization to the joint kernel Radon–Nikodym version. -/
theorem evidence_iid_higher [MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    {W : Set Θ} (hW : MeasurableSet W) (hK : ∀ θ ∈ W, K θ = sampleLaw (q θ) n)
    (hn : 0 < n) (hp : 2 ≤ p) (he : 0 < ε) {D : ℝ} (hd : 0 < D)
    (hm : ∀ θ ∈ W, ∃ hf : FiniteKL P (q θ), (kl P (q θ)).toReal ≤ ε^2 ∧
      centeredLogMoment P (q θ) p hf ≤ ENNReal.ofReal (ε^p)) :
    sampleLaw P n {x | (∫⁻ θ, ratio (sampleLaw P n) K x θ ∂π) <
        ENNReal.ofReal (Real.exp (-((1+D)*(n*ε^2)))) * π W} ≤
      ENNReal.ofReal (productMomentConstant p * (D * Real.sqrt n * ε)^(-p)) :=
  evidence_iid_higher_weights_le q hW hK (measurable_ratio _ _) (fun θ _ => ratio_ae _ _ θ)
    hn hp he hd hm

end NonparametricBayes
