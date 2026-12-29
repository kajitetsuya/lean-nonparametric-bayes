/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxFamily
public import NonparametricBayes.Survival.CoxScore

/-! # The score of the projection error in the Cox model
The score of the difference between the projection of the least favorable direction and this direction has mean zero. Its second moment is at most a constant times the square of the uniform size of the difference.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes.CoxGap
open HazardExpansion HazardLaplace HazardPath CoxExpansion CoxPairing CoxDirection CoxMarginal CoxFamily CoxScore SumBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {M : Moments V} {C m L B r c : ℝ} {l₀ b : ℝ → ℝ} {θ₀ a : V} {J n : ℕ}

/-- The constant in the bound for the second moment. -/
def gapConstant (θ₀ : V) (l₀ : ℝ → ℝ) (c : ℝ) : ℝ := 2*(Real.exp (‖θ₀‖*c)*∫ x, l₀ x ∂unit)+2*(Real.exp (‖θ₀‖*c)*∫ x, l₀ x ∂unit)^2

theorem measurable_missing (h : Smooth M C m L) (hb : Measurable b) : Measurable (missing J M a b) := measurable_projection.sub (measurable_least h hb)

/-- The difference of the scores is the score of the difference. -/
theorem gap_eq (h : Smooth M C m L) (hl₀ : Integrable l₀ unit) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (d : Fin n → ℝ × Bool × V) :
    coxScore unit θ₀ l₀ d a (projection J M a b)-coxScore unit θ₀ l₀ d a (least M a b) = coxScore unit θ₀ l₀ d 0 (missing J M a b) := by
  have hm (x : ℝ) : |missing J M a b x| ≤ size C m B a+size C m B a :=
      (abs_sub _ _).trans (add_le_add (abs_projection_le_size h hb hB x) (abs_least_le_size h hB x))
  have k :=
      coxScore_add (θ₀ := θ₀) (d := d) hl₀ (measurable_missing (J := J) (a := a) h hb) hm
        (measurable_least (a := a) h hb) (abs_least_le_size h hB) 0 a
  have e : (fun x => missing J M a b x+least M a b x) = projection J M a b := funext fun x => sub_add_cancel _ _
  rw [e,zero_add] at k
  rw [k,add_sub_cancel_right]

omit [InnerProductSpace ℝ V] in
theorem variance_le (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x) {g : ℝ → ℝ} (hg : Measurable g) (hr : ∀ x, |g x| ≤ r) : scoreVariance unit θ₀ l₀ c (0 : V) g ≤ r^2*gapConstant θ₀ l₀ c := by
  have hE := Real.exp_nonneg (‖θ₀‖*c)
  have hI : 0 ≤ ∫ x, l₀ x ∂unit := integral_nonneg hp₀
  have hr₀ : 0 ≤ r := (abs_nonneg _).trans (hr 0)
  have s₁ : squareMass unit (‖(0 : V)‖*c) g l₀ ≤ r^2*∫ x, l₀ x ∂unit := by
    rw [squareMass,← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hp₀ x) (sq_nonneg _)) (hl₀.const_mul _) (ae_of_all _ fun x => ?_)
    change l₀ x*(‖(0 : V)‖*c+|g x|)^2 ≤ r^2*l₀ x
    rw [norm_zero,zero_mul,zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hr x) 2) (hp₀ x)
  have s₂ : mass unit (‖(0 : V)‖*c) g l₀ ≤ r*∫ x, l₀ x ∂unit := by
    have := mass_le hl₀ hp₀ hg hr (‖(0 : V)‖*c)
    rw [norm_zero,zero_mul,zero_add] at this
    rw [norm_zero,zero_mul]
    exact this
  have s₃ : 0 ≤ mass unit (‖(0 : V)‖*c) g l₀ := mass_nonneg (by rw [norm_zero,zero_mul]) hp₀
  have t₁ := mul_le_mul_of_nonneg_left s₁ hE
  have t₂ := pow_le_pow_left₀ (mul_nonneg hE s₃) (mul_le_mul_of_nonneg_left s₂ hE) 2
  rw [scoreVariance,gapConstant]
  nlinarith

variable [MeasurableSpace V] [BorelSpace V] {P : Measure (ℝ × Bool × V)} [IsProbabilityMeasure P]

theorem measurable_gap (h : Smooth M C m L) (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) :
    Measurable fun d : Fin n → ℝ × Bool × V => coxScore unit θ₀ l₀ d a (projection J M a b)-coxScore unit θ₀ l₀ d a (least M a b) := by
  have m₁ :=
      measurable_normalized (n := n)
        (measurable_term (θ₀ := θ₀) (a := a) hl₀ hp₀
          (measurable_projection (J := J) (M := M) (a := a) (b := b))
            (abs_projection_le_size h hb hB))
  have m₂ :=
      measurable_normalized (n := n)
        (measurable_term (θ₀ := θ₀) (a := a) hl₀ hp₀ (measurable_least (a := a) h hb)
          (abs_least_le_size h hB))
  exact m₁.sub m₂

/-- The second moment of the score of the projection error. -/
theorem gap_square_le (h : Smooth M C m L) (hP : Compensated P unit θ₀ l₀)
    (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B)
      (hc : 0 ≤ c) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c)
    (hr : 0 ≤ r) (hd : ∀ x ∈ Ioc (0 : ℝ) 1, |projection J M a b x-slope M a b x| ≤ r) :
    ∫⁻ d, ENNReal.ofReal ((coxScore unit θ₀ l₀ d a (projection J M a b)-coxScore unit θ₀ l₀ d a (least M a b))^2) ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal (r^2*gapConstant θ₀ l₀ c) := by
  have hm := missing_le hr hd
  have mm := measurable_missing (J := J) (a := a) h hb
  simp only [gap_eq h hl₀ hb hB]
  exact ((centered_term (θ₀ := θ₀) (a := 0) hP hl₀ hp₀ mm hm hc hz).second_moment_le n).trans
      (ENNReal.ofReal_le_ofReal (variance_le hl₀ hp₀ mm hm))

end NonparametricBayes.CoxGap
end
