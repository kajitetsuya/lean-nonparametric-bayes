/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.EntropyTransfer

/-! # Exponential integrability from posterior tails
Zhang and Gao, Convergence rates of variational posterior distributions,
arXiv:1712.02519, Theorem 2.1, PDF p. 6. It suffices to test at
integer levels of the scaled excess loss, even for infinite losses.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

theorem expLoss_le (x : ℝ≥0∞) :
    expLoss x ≤ ∑' k : ℕ, if k ≤ x then ENNReal.ofReal (Real.exp (k+1)) else 0 := by
  let f := fun k : ℕ => if (k:ℝ≥0∞) ≤ x then ENNReal.ofReal (Real.exp (k+1)) else 0
  by_cases h : x = ∞
  · suffices (∑' k, f k) = ∞ by exact le_top.trans_eq this.symm
    by_contra hn
    obtain ⟨k,hk⟩ := exists_nat_gt (∑' k, f k).toReal
    have he := ENNReal.toReal_mono hn (le_tsum (f := f) k)
    unfold f at he
    rw [ite_eq_left (show (k:ℝ≥0∞) ≤ x by rw [h]; exact le_top),
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at he
    linarith [Real.add_one_le_exp ((k:ℝ)+1)]
  let k := ⌊x.toReal⌋₊
  have hk : (k:ℝ≥0∞) ≤ x := by
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le
  refine le_trans ?_ (le_tsum (f := f) k)
  unfold f expLoss
  rw [ite_eq_left hk,ite_eq_right h]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (Nat.lt_floor_add_one _).le)

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

theorem lintegral_expLoss_le {d : Θ → ℝ≥0∞} (hd : Measurable d) (R : Measure Θ) :
    (∫⁻ θ, expLoss (d θ) ∂R) ≤
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (k+1)) * R {θ | k ≤ d θ} := by
  let c := fun k : ℕ => ENNReal.ofReal (Real.exp (k+1))
  let A := fun k : ℕ => {θ | k ≤ d θ}
  have ha (k) : MeasurableSet (A k) := measurableSet_le measurable_const hd
  let f := fun k : ℕ => (A k).indicator (fun _ => c k)
  have hm (k) : Measurable (f k) := measurable_const.indicator (ha k)
  calc
    _ ≤ ∫⁻ θ, ∑' k, f k θ ∂R := by
      apply lintegral_mono
      intro θ
      simpa only [f,Set.indicator_apply,A,c,mem_ofPred_eq] using expLoss_le (d θ)
    _ = ∑' k, ∫⁻ θ, f k θ ∂R := lintegral_tsum fun k => (hm k).aemeasurable
    _ = _ := by
      refine tsum_congr fun k => ?_
      unfold f
      rw [lintegral_indicator (ha k),setLIntegral_const]

/-- The constant that bounds the exponential moment in terms of a tail constant `B`. -/
def expTailConstant (B : ℝ≥0∞) :=
  (ENNReal.ofReal (Real.exp 1) * B) * (1-ENNReal.ofReal (Real.exp (-1)))⁻¹

theorem expTailConstant_ne_top {B : ℝ≥0∞} (h : B ≠ ∞) : expTailConstant B ≠ ∞ := by
  have hx : ENNReal.ofReal (Real.exp (-1)) < 1 := by
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h)
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hx).ne')

theorem lintegral_expLoss_le_expTailConstant {P : Measure X} {R : Kernel X Θ}
    {d : Θ → ℝ≥0∞} (hd : Measurable d) {B : ℝ≥0∞}
    (h : ∀ k : ℕ, (∫⁻ x, R x {θ | k ≤ d θ} ∂P) ≤
      B * ENNReal.ofReal (Real.exp (-2*k))) :
    (∫⁻ x, ∫⁻ θ, expLoss (d θ) ∂R x ∂P) ≤ expTailConstant B := by
  apply (lintegral_mono (fun x => lintegral_expLoss_le hd (R x))).trans
  have hm (k : ℕ) : Measurable (fun x => R x {θ | k ≤ d θ}) :=
    R.measurable_coe (measurableSet_le measurable_const hd)
  rw [lintegral_tsum (f := fun (k : ℕ) x => ENNReal.ofReal (Real.exp (k+1)) * R x {θ | k ≤ d θ})
    fun k => (measurable_const.mul (hm k)).aemeasurable,
    expTailConstant,← ENNReal.tsum_geometric,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  rw [lintegral_const_mul _ (hm k)]
  apply (mul_le_mul' le_rfl (h k)).trans_eq
  rw [mul_left_comm, mul_comm _ B, mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_natCast_mul,← Real.exp_add]
  ring_nf

end NonparametricBayes
