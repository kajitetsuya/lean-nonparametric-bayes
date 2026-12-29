/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.ScoreLaplace

/-! # Normalized sums of bounded centered random variables
The second moment and the Laplace transform of the sum of n independent copies of a bounded random variable with mean zero, divided by √n.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.SumBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ} {D V κ : ℝ}

/-- The normalized sum. -/
def normalized {n : ℕ} (T : Ω → ℝ) (d : Fin n → Ω) : ℝ := (∑ i, T (d i))/√(n : ℝ)

theorem measurable_normalized {n : ℕ} (hT : Measurable T) : Measurable (normalized (n := n) T) :=
  (Finset.measurable_fun_sum _ fun i _ => hT.comp (measurable_pi_apply i)).div_const _

/-- The conditions for one random variable. -/
structure Centered (P : Measure Ω) (T : Ω → ℝ) (D V : ℝ) : Prop where
  measurable : Measurable T
  bound : ∀ᵐ z ∂P, |T z| ≤ D
  mean : ∫ z, T z ∂P = 0
  square : ∫ z, T z^2 ∂P ≤ V

variable [IsProbabilityMeasure P]

theorem Centered.memLp (h : Centered P T D V) : MemLp T 2 P := MemLp.of_bound h.measurable.aestronglyMeasurable D h.bound

omit [IsProbabilityMeasure P] in
theorem Centered.nonneg (h : Centered P T D V) : 0 ≤ V := (integral_nonneg fun z => sq_nonneg (T z)).trans h.square

/-- The second moment of the normalized sum. -/
theorem Centered.second_moment_le (h : Centered P T D V) (n : ℕ) : ∫⁻ d,
    ENNReal.ofReal (normalized T d^2) ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal V := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : ∀ d : Fin 0 → Ω, normalized T d^2 = 0 := fun d => by simp [normalized]
    simp only [e]
    simp
  have hr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL := h.memLp
  have pe (i : Fin n) := measurePreserving_eval (fun _ : Fin n => P) i
  have li (i : Fin n) : MemLp (fun d : Fin n → Ω => T (d i)) 2 (Measure.pi fun _ : Fin n => P) := hL.comp_measurePreserving (pe i)
  have hs := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ => T) fun _ => hL
  have mS : Measurable (∑ i : Fin n, fun d : Fin n → Ω => T (d i)) := by
    have e : (∑ i : Fin n, fun d : Fin n → Ω => T (d i)) = fun d => ∑ i, T (d i) := by
      funext d
      exact Finset.sum_apply _ _ _
    rw [e]
    exact Finset.measurable_fun_sum _ fun i _ => h.measurable.comp (measurable_pi_apply i)
  have h₁ : ∫ d, (∑ i : Fin n, fun d : Fin n → Ω => T (d i)) d ∂Measure.pi (fun _ : Fin n => P) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (li i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h₂ := integral_map (μ := Measure.pi fun _ : Fin n => P) (measurable_pi_apply i).aemeasurable (f := T) h.measurable.aestronglyMeasurable
    rw [← h₂]
    have h₃ : (Measure.pi fun _ : Fin n => P).map (fun d => d i) = P := (pe i).map_eq
    rw [h₃,h.mean]
  rw [variance_of_integral_eq_zero mS.aemeasurable h₁] at hs
  simp only [Finset.sum_apply] at hs
  have iS : Integrable (fun d : Fin n → Ω => normalized T d^2) (Measure.pi fun _ : Fin n => P) := by
    have := ((memLp_finsetSum Finset.univ fun i _ => li i).integrable_sq).div_const (n : ℝ)
    refine this.congr (Filter.Eventually.of_forall fun d => ?_)
    change (∑ i, T (d i))^2/n = ((∑ i, T (d i))/√(n : ℝ))^2
    rw [div_pow,Real.sq_sqrt hr.le]
  rw [← ofReal_integral_eq_lintegral_ofReal iS (Filter.Eventually.of_forall fun d => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [normalized,div_pow,Real.sq_sqrt hr.le]
  rw [integral_div,hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hr.ne',variance_of_integral_eq_zero h.measurable.aemeasurable h.mean]
  exact h.square

/-- The Laplace transform of one random variable. -/
theorem Centered.laplace_le (h : Centered P T D V) {u : ℝ} (hu : abs u*D ≤ κ) : ∫⁻ z,
    ENNReal.ofReal (Real.exp (u*T z)) ∂P ≤ ENNReal.ofReal (Real.exp (u^2*(Real.exp κ*V))) := by
  have i₁ : Integrable T P := h.memLp.integrable one_le_two
  have i₂ : Integrable (fun z => T z^2) P := h.memLp.integrable_sq
  have h₁ : ∀ᵐ z ∂P, Real.exp (u*T z) ≤ 1+u*T z+u^2*Real.exp κ*T z^2 := h.bound.mono fun z hz => by
    have h₂ : |u*T z| ≤ κ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hz (abs_nonneg u)).trans hu
    have h₃ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) (sq_nonneg (u*T z))
    have h₄ := ScoreLaplace.exp_le (u*T z)
    have e : u^2*Real.exp κ*T z^2 = (u*T z)^2*Real.exp κ := by ring
    rw [e]
    linarith
  have j₁ : Integrable (fun z => 1+u*T z) P := (integrable_const 1).add (i₁.const_mul u)
  have j₂ : Integrable (fun z => u^2*Real.exp κ*T z^2) P := i₂.const_mul _
  have j₃ : Integrable (fun z => 1+u*T z+u^2*Real.exp κ*T z^2) P := j₁.add j₂
  refine (lintegral_mono_ae (h₁.mono fun z hz => ENNReal.ofReal_le_ofReal hz)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal j₃ (h₁.mono fun z hz => (Real.exp_nonneg _).trans hz)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e₁ : ∫ z, (1+u*T z) ∂P = 1 := by
    rw [integral_add (integrable_const 1) (i₁.const_mul u),integral_const_mul,h.mean,integral_const]
    simp
  rw [integral_add j₁ j₂,e₁,integral_const_mul]
  have h₅ := mul_le_mul_of_nonneg_left h.square (by positivity : 0 ≤ u^2*Real.exp κ)
  linarith [Real.add_one_le_exp (u^2*(Real.exp κ*V))]

/-- The Laplace transform of the normalized sum. -/
theorem Centered.sum_laplace_le (h : Centered P T D V) {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs : abs s*D ≤ κ*√(n : ℝ)) : ∫⁻ d,
      ENNReal.ofReal (Real.exp (s*normalized T d)) ∂Measure.pi (fun _ : Fin n => P) ≤
        ENNReal.ofReal (Real.exp (s^2*(Real.exp κ*V))) := by
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let f : Ω → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (s/√(n : ℝ)*T z))
  have mf : Measurable f := (Real.measurable_exp.comp (h.measurable.const_mul _)).ennreal_ofReal
  have e (d : Fin n → Ω) : ENNReal.ofReal (Real.exp (s*normalized T d)) = ∏ i, f (d i) := by
    rw [normalized,← ENNReal.ofReal_prod_of_nonneg fun i _ => Real.exp_nonneg _,← Real.exp_sum,← Finset.mul_sum]
    congr 2
    ring
  simp only [e]
  rw [lintegral_pi_prod (P := fun _ : Fin n => P) (f := fun _ => f) fun _ => mf]
  have h₁ : ∫⁻ z, f z ∂P ≤ ENNReal.ofReal (Real.exp ((s/√(n : ℝ))^2*(Real.exp κ*V))) := by
    refine h.laplace_le ?_
    rw [abs_div,abs_of_pos hr,div_mul_eq_mul_div,div_le_iff₀ hr]
    exact hs
  refine (Finset.prod_le_prod fun _ _ => h₁).trans (le_of_eq ?_)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_natCast_mul]
  congr 2
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

end NonparametricBayes.SumBounds
end
