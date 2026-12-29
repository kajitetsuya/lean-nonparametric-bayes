/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.PosteriorExponentialMoment

/-! # Expected variational loss from discrete posterior tails
Zhang and Gao, Convergence rates of variational posterior distributions,
arXiv:1712.02519, Theorem 2.1, PDF p. 6, (3)–(4).
Loss and approximation costs can be infinite.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P]
    {R Q : Kernel X Θ} [IsMarkovKernel R] [IsMarkovKernel Q]

theorem variational_loss_le_of_tails {L : Θ → ℝ≥0∞} (hL : Measurable L)
    {a b : ℝ≥0∞} (hb : b ∈ Ioo (0:ℝ≥0∞) ∞)
    {B : ℝ≥0∞} (hB : 1 ≤ B)
    (h : ∀ k : ℕ, 0 < k → (∫⁻ x, R x {θ | a+b*k ≤ L θ} ∂P) ≤
      B * ENNReal.ofReal (Real.exp (-2*k)))
    (S : Set (Measure Θ)) (hQ : ∀ᵐ x ∂P, ∀ q ∈ S, klDiv (Q x) (R x) ≤ klDiv q (R x)) :
    (∫⁻ x, ∫⁻ θ, L θ ∂Q x ∂P) ≤ a + b *
      ((⨅ q ∈ S, ∫⁻ x, klDiv q (R x) ∂P) + expTailConstant B) := by
  let d := fun θ => (L θ - a) / b
  have hd : Measurable d := (hL.sub measurable_const).div measurable_const
  have hm : (∫⁻ x, ∫⁻ θ, expLoss (d θ) ∂R x ∂P) ≤ expTailConstant B := by
    refine lintegral_expLoss_le_expTailConstant hd fun k => ?_
    by_cases hk : k = 0
    · simpa [hk] using hB
    refine (lintegral_mono (fun x => measure_mono ?_)).trans (h k (Nat.pos_of_ne_zero hk))
    intro θ hθ
    have hu : b*k ≤ L θ - a := by
      rw [mul_comm]
      exact (ENNReal.le_div_iff_mul_le (.inl hb.1.ne') (.inl hb.2.ne)).mp hθ
    have hpos : 0 < b * k := pos_iff_ne_zero.mpr (mul_ne_zero hb.1.ne' (by exact_mod_cast hk))
    have hl : a ≤ L θ := (lt_of_lt_of_le hpos hu |> tsub_pos_iff_lt.mp).le
    exact (add_le_add le_rfl hu).trans_eq (add_tsub_cancel_of_le hl)
  have hu := variational_oracle_le P Q R hd hm S hQ
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul' le_rfl hu))
  have hi (x : X) : (∫⁻ θ, L θ ∂Q x) ≤ a + b * ∫⁻ θ, d θ ∂Q x := by
    calc
      _ ≤ ∫⁻ θ, a + b * d θ ∂Q x := by
        refine lintegral_mono fun θ => ?_
        unfold d
        rw [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hb.1.ne' hb.2.ne,one_mul]
        exact le_add_tsub
      _ = _ := by
        rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
          lintegral_const_mul' _ _ hb.2.ne]
  apply (lintegral_mono hi).trans_eq
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul' _ _ hb.2.ne]

end NonparametricBayes
