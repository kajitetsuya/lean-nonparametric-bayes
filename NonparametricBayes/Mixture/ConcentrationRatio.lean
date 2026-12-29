/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The posterior law of the concentration parameter for a bounded number of clusters
Ascolani, Lijoi, Rebaudo, and Zanella, arXiv:2205.12924v1, assumptions A1 to A3 and Proposition 3. The prior law of the concentration parameter has a density that behaves like a power at zero, and it has an exponential moment. If the number of clusters is bounded, then the concentration parameter tends to zero at the rate 1/log n. The bound in this file has an exponential factor, which controls all larger numbers of clusters at once.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal
namespace NonparametricBayes.ConcentrationRatio

/-- The product over i < n of (1+α/(i+1))⁻¹. The ascending factorial of α of the order n+1 is α n! divided by this product. -/
def decay (n : ℕ) (α : ℝ) : ℝ := ∏ i ∈ range n, (1+α/(i+1))⁻¹

theorem decay_nonneg (n : ℕ) {α : ℝ} (h : 0 ≤ α) : 0 ≤ decay n α := prod_nonneg fun _ _ => by positivity

theorem decay_pos (n : ℕ) {α : ℝ} (h : 0 ≤ α) : 0 < decay n α := prod_pos fun _ _ => by positivity

theorem decay_anti (n : ℕ) {α β : ℝ} (h : 0 ≤ α) (h' : α ≤ β) : decay n β ≤ decay n α := by
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · have := h.trans h'
    positivity
  · gcongr

theorem harmonic_eq (n : ℕ) : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ range n, ((i : ℝ)+1)⁻¹ := by
  rw [harmonic]
  push_cast
  rfl

theorem decay_ge (n : ℕ) {α : ℝ} (h : 0 ≤ α) : Real.exp (-(α*harmonic n)) ≤ decay n α := by
  rw [harmonic_eq,mul_sum,← sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
  rw [Real.exp_neg]
  have h₁ := Real.add_one_le_exp (α*((i : ℝ)+1)⁻¹)
  refine inv_anti₀ (by positivity) ?_
  rw [div_eq_mul_inv]
  linarith

theorem decay_le (n : ℕ) {α : ℝ} (h : 0 ≤ α) (h₁ : α ≤ 1) : decay n α ≤ Real.exp (-(α*harmonic n/2)) := by
  rw [harmonic_eq,mul_div_right_comm,mul_sum,← sum_neg_distrib,Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  rw [Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) ?_
  have hi : (0 : ℝ) < (i : ℝ)+1 := by positivity
  set x := α/((i : ℝ)+1) with hx
  have x₀ : 0 ≤ x := by positivity
  have x₁ : x ≤ 1 := (div_le_one hi).mpr (h₁.trans (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]))
  have e : α/2*((i : ℝ)+1)⁻¹ = x/2 := by rw [hx]; ring
  rw [e]
  -- exp(x/2) is at most 1/(1-x/2), and (1+x)(1-x/2) is at least 1
  have h₂ := Real.add_one_le_exp (-(x/2))
  have h₃ : Real.exp (x/2)*Real.exp (-(x/2)) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h₄ := Real.exp_pos (x/2)
  nlinarith [mul_le_mul_of_nonneg_left h₂ h₄.le,mul_nonneg x₀ (sub_nonneg.mpr x₁)]

/-- A form of the assumptions A1 to A3 of the paper. The prior law has a density p, which behaves like a power β at zero, and the prior law has an exponential moment of the order C. The assumption A3 with a rate larger than C implies the moment condition. The total mass need not be one. -/
structure Prior (p : ℝ → ℝ) (β ε δ C : ℝ) : Prop where
  measurable : Measurable p
  nonneg : ∀ α, 0 ≤ p α
  exponent : -1 < β
  range_pos : 0 < ε
  range_le : ε ≤ 1
  constant_pos : 0 < δ
  lower : ∀ α ∈ Ioo 0 ε, δ⁻¹*α^β ≤ p α
  upper : ∀ α ∈ Ioo 0 ε, p α ≤ δ*α^β
  moment_nonneg : 0 ≤ C
  integrable : IntegrableOn p (Ioi 0)
  moment : ∀ t : ℕ, IntegrableOn (fun α => α^t*Real.exp (C*α)*p α) (Ioi 0)

theorem decay_le_one (n : ℕ) {α : ℝ} (h : 0 ≤ α) : decay n α ≤ 1 :=
  prod_le_one₀ (fun _ _ => by positivity) fun i _ => inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

theorem measurable_decay (n : ℕ) : Measurable (decay n) :=
  Finset.measurable_fun_prod _ fun _ _ => (measurable_const.add (measurable_id.div_const _)).inv

theorem one_le_harmonic {n : ℕ} (hn : 0 < n) : (1 : ℝ) ≤ harmonic n := by
  rw [harmonic_eq]
  exact (by simp : (1 : ℝ) ≤ (((0 : ℕ) : ℝ)+1)⁻¹).trans (single_le_sum (f := fun i : ℕ => ((i : ℝ)+1)⁻¹) (fun i _ => by positivity) (Finset.mem_range.mpr hn))

/-- A power is at most a multiple of an exponential function. -/
theorem rpow_le_exp {s b : ℝ} (hb : 0 < b) {x : ℝ} (hx : 1 ≤ x) : x^s ≤ (⌈s⌉₊.factorial : ℝ)*(b⁻¹)^⌈s⌉₊*Real.exp (b*x) := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have h₁ : x^s ≤ x^⌈s⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil s)
  have h₂ := Real.pow_div_factorial_le_exp (b*x) (by positivity) ⌈s⌉₊
  have hf : (0 : ℝ) < (⌈s⌉₊.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_iff₀ hf,mul_pow] at h₂
  have h₃ : x^⌈s⌉₊ = (b⁻¹)^⌈s⌉₊*(b^⌈s⌉₊*x^⌈s⌉₊) := by rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ hb.ne',one_pow,one_mul]
  calc x^s ≤ (b⁻¹)^⌈s⌉₊*(b^⌈s⌉₊*x^⌈s⌉₊) := h₁.trans h₃.le
    _ ≤ (b⁻¹)^⌈s⌉₊*(Real.exp (b*x)*⌈s⌉₊.factorial) := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

variable {p : ℝ → ℝ} {β ε δ C : ℝ}

theorem Prior.integrableOn_pow_mul_exp (h : Prior p β ε δ C) (t n : ℕ) :
    IntegrableOn (fun α => α^t*Real.exp (C*α)*decay n α*p α) (Ioi 0) := by
  refine (h.moment t).mono' ((((measurable_id.pow_const t).mul ((measurable_id.const_mul C).exp)).mul (measurable_decay n)).mul h.measurable).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun α hα => ?_)
  have hα' : (0 : ℝ) < α := hα
  have h₁ := decay_nonneg n hα'.le
  have h₂ := h.nonneg α
  change |α^t*Real.exp (C*α)*decay n α*p α| ≤ _
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (decay_le_one n hα'.le)) h₂

theorem Prior.integrableOn_pow_mul_decay_mul (h : Prior p β ε δ C) (t n : ℕ) :
    IntegrableOn (fun α => α^t*decay n α*p α) (Ioi 0) := by
  refine (h.moment t).mono' (((measurable_id.pow_const t).mul (measurable_decay n)).mul h.measurable).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun α hα => ?_)
  have hα' : (0 : ℝ) < α := hα
  have h₁ := decay_nonneg n hα'.le
  have h₂ := h.nonneg α
  change |α^t*decay n α*p α| ≤ _
  rw [abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) h₂
  exact (decay_le_one n hα'.le).trans (Real.one_le_exp (mul_nonneg h.moment_nonneg hα'.le))

/-- The lower bound for the evidence of t+1 clusters. -/
theorem Prior.le_denominator (h : Prior p β ε δ C) (t : ℕ) {n : ℕ} (hn : 0 < n) :
    δ⁻¹*Real.exp (-ε)*(ε^((t : ℝ)+β+1)/((t : ℝ)+β+1))*((harmonic n : ℝ))^(-((t : ℝ)+β+1)) ≤ ∫ α in Ioi 0, α^t*decay n α*p α := by
  have hH := one_le_harmonic hn
  set H : ℝ := ((harmonic n : ℚ) : ℝ)
  have hH₀ : 0 < H := one_pos.trans_le hH
  have hs : 0 < (t : ℝ)+β+1 := by linarith [h.exponent,(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hu : 0 < ε/H := div_pos h.range_pos hH₀
  have hδ := h.constant_pos
  have n₀ (α : ℝ) (hα : α ∈ Ioi (0 : ℝ)) : 0 ≤ α^t*decay n α*p α := mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hα) _) (decay_nonneg n (le_of_lt hα))) (h.nonneg α)
  have i₁ : IntegrableOn (fun α : ℝ => α^((t : ℝ)+β)) (Ioo 0 (ε/H)) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ε/H) (r := (t : ℝ)+β) (by linarith)).1
    exact this.mono_set Ioo_subset_Ioc_self
  have e₁ : ∫ α in Ioo 0 (ε/H), α^((t : ℝ)+β) = ε^((t : ℝ)+β+1)/((t : ℝ)+β+1)*H^(-((t : ℝ)+β+1)) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hu.le,integral_rpow (Or.inl (by linarith)),Real.zero_rpow hs.ne',sub_zero,Real.div_rpow h.range_pos.le hH₀.le,Real.rpow_neg hH₀.le]
    ring
  calc δ⁻¹*Real.exp (-ε)*(ε^((t : ℝ)+β+1)/((t : ℝ)+β+1))*H^(-((t : ℝ)+β+1)) = ∫ α in Ioo 0 (ε/H), δ⁻¹*Real.exp (-ε)*α^((t : ℝ)+β) := by
        rw [integral_const_mul,e₁]
        ring
    _ ≤ ∫ α in Ioo 0 (ε/H), α^t*decay n α*p α := by
        refine setIntegral_mono_on (i₁.const_mul _)
            ((h.integrableOn_pow_mul_decay_mul t n).mono_set Ioo_subset_Ioi_self) measurableSet_Ioo
              fun α hα => ?_
        have hα₀ : 0 < α := hα.1
        have hα₁ : α*H < ε := (lt_div_iff₀ hH₀).mp hα.2
        have hα₂ : α < ε := (le_mul_of_one_le_right hα₀.le hH).trans_lt hα₁
        have h₁ : Real.exp (-ε) ≤ decay n α := (Real.exp_le_exp.mpr (neg_le_neg hα₁.le)).trans (decay_ge n hα₀.le)
        have h₂ := h.lower α ⟨hα₀,hα₂⟩
        rw [Real.rpow_add hα₀,Real.rpow_natCast]
        have h₃ : 0 ≤ α^β := (Real.rpow_pos_of_pos hα₀ β).le
        calc δ⁻¹*Real.exp (-ε)*(α^t*α^β) = α^t*Real.exp (-ε)*(δ⁻¹*α^β) := by ring
          _ ≤ α^t*decay n α*p α := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity) (mul_nonneg (by positivity) (decay_nonneg n hα₀.le))
    _ ≤ _ := setIntegral_mono_set (h.integrableOn_pow_mul_decay_mul t n)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall n₀))
        (.of_subset Ioo_subset_Ioi_self)

/-- The upper bound for the evidence of more clusters, with an exponential factor. -/
theorem Prior.exists_integral_restrict_volume_le_harmonic_rpow (h : Prior p β ε δ C) (t : ℕ) : ∃ G,
    0 ≤ G ∧ ∀ n : ℕ, 0 < n → ∫ α in Ioi 0, α^(t+1)*Real.exp (C*α)*decay n α*p α ≤
      G*((harmonic n : ℝ))^(-((t : ℝ)+β+2)) := by
  set s : ℝ := (t : ℝ)+β+2 with hs'
  have hs : 0 < s := by linarith [h.exponent,(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hε := h.range_pos
  have hδ := h.constant_pos
  have hC := h.moment_nonneg
  set K := ∫ α in Ioi 0, α^(t+1)*Real.exp (C*α)*p α
  have hK : 0 ≤ K := setIntegral_nonneg measurableSet_Ioi fun α hα => mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hα) _) (Real.exp_pos _).le) (h.nonneg α)
  set F : ℝ := (⌈s⌉₊.factorial : ℝ)*((ε/2)⁻¹)^⌈s⌉₊
  have hF : 0 ≤ F := by positivity
  have hΓ := Real.Gamma_pos_of_pos hs
  refine ⟨δ*Real.exp (C*ε)*(2^s*Real.Gamma s)+F*K,by positivity,fun n hn => ?_⟩
  have hH := one_le_harmonic hn
  set H : ℝ := ((harmonic n : ℚ) : ℝ)
  have hH₀ : 0 < H := one_pos.trans_le hH
  have e₁ : ∫ α in Ioi (0 : ℝ), α^(s-1)*Real.exp (-(H/2*α)) = 2^s*Real.Gamma s*H^(-s) := by
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity),one_div_div,Real.div_rpow zero_le_two hH₀.le,Real.rpow_neg hH₀.le]
    ring
  have i₁ : IntegrableOn (fun α : ℝ => α^(s-1)*Real.exp (-(H/2*α))) (Ioi 0) := by
    by_contra hn'
    rw [integral_undef hn'] at e₁
    have : 0 < 2^s*Real.Gamma s*H^(-s) := by positivity
    exact this.ne e₁
  have h₂ : Real.exp (-(ε*H/2)) ≤ F*H^(-s) := by
    have := rpow_le_exp (s := s) (b := ε/2) (by positivity) hH
    rw [Real.rpow_neg hH₀.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hH₀ s)]
    calc Real.exp (-(ε*H/2))*H^s ≤ Real.exp (-(ε*H/2))*(F*Real.exp (ε/2*H)) := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = F*(Real.exp (-(ε*H/2))*Real.exp (ε/2*H)) := by ring
      _ = F := by rw [← Real.exp_add,show -(ε*H/2)+ε/2*H = 0 by ring,Real.exp_zero,mul_one]
  calc ∫ α in Ioi 0, α^(t+1)*Real.exp (C*α)*decay n α*p α ≤ ∫ α in Ioi 0, (δ*Real.exp (C*ε)*(α^(s-1)*Real.exp (-(H/2*α)))+Real.exp (-(ε*H/2))*(α^(t+1)*Real.exp (C*α)*p α)) := by
        refine setIntegral_mono_on (h.integrableOn_pow_mul_exp (t+1) n)
            ((i₁.const_mul _).add ((h.moment (t+1)).const_mul _)) measurableSet_Ioi fun α hα => ?_
        have hα₀ : 0 < α := hα
        have hp := h.nonneg α
        have hr : 0 ≤ α^(s-1) := (Real.rpow_pos_of_pos hα₀ _).le
        rcases lt_or_ge α ε with h₁ | h₁
        · refine le_add_of_le_of_nonneg ?_ (by positivity)
          have h₃ : Real.exp (C*α) ≤ Real.exp (C*ε) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₁.le hC)
          have h₄ : decay n α ≤ Real.exp (-(H/2*α)) := (decay_le n hα₀.le (h₁.le.trans h.range_le)).trans_eq (by congr 1; ring)
          have h₅ : α^(s-1) = α^(t+1)*α^β := by
            rw [← Real.rpow_natCast,← Real.rpow_add hα₀]
            congr 1
            push_cast
            rw [hs']
            ring
          have h₆ : 0 ≤ α^β := (Real.rpow_pos_of_pos hα₀ β).le
          rw [h₅]
          calc α^(t+1)*Real.exp (C*α)*decay n α*p α ≤ α^(t+1)*Real.exp (C*ε)*Real.exp (-(H/2*α))*(δ*α^β) :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (by positivity)) h₄ (decay_nonneg n hα₀.le) (by positivity)) (h.upper α ⟨hα₀,h₁⟩) hp (by positivity)
            _ = _ := by ring
        · refine le_add_of_nonneg_of_le (by positivity) ?_
          have h₃ : decay n α ≤ Real.exp (-(ε*H/2)) := (decay_anti n hε.le h₁).trans (decay_le n hε.le h.range_le)
          calc α^(t+1)*Real.exp (C*α)*decay n α*p α = decay n α*(α^(t+1)*Real.exp (C*α)*p α) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = δ*Real.exp (C*ε)*(2^s*Real.Gamma s*H^(-s))+Real.exp (-(ε*H/2))*K := by
        rw [integral_add (i₁.const_mul _) ((h.moment (t+1)).const_mul _),integral_const_mul,integral_const_mul,e₁]
    _ ≤ δ*Real.exp (C*ε)*(2^s*Real.Gamma s*H^(-s))+F*H^(-s)*K := add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ hK)
    _ = _ := by ring

/-- The posterior mean of α exp(Cα) for t+1 clusters is of the order 1/log n. -/
theorem Prior.exists_ratio (h : Prior p β ε δ C) (t : ℕ) : ∃ G, 0 ≤ G ∧ ∀ n : ℕ, 0 < n →
    ∫ α in Ioi 0, α^(t+1)*Real.exp (C*α)*decay n α*p α ≤ G*((harmonic n : ℝ))⁻¹*∫ α in Ioi 0,
      α^t*decay n α*p α := by
  obtain ⟨G,hG,h₁⟩ := h.exists_integral_restrict_volume_le_harmonic_rpow t
  have hs : 0 < (t : ℝ)+β+1 := by linarith [h.exponent,(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hδ := h.constant_pos
  have hε := h.range_pos
  set D := δ⁻¹*Real.exp (-ε)*(ε^((t : ℝ)+β+1)/((t : ℝ)+β+1)) with hD'
  have hD : 0 < D := by positivity
  refine ⟨G/D,by positivity,fun n hn => (h₁ n hn).trans ?_⟩
  have h₂ := h.le_denominator t hn
  have hH₀ : (0 : ℝ) < harmonic n := one_pos.trans_le (one_le_harmonic hn)
  have e : ((harmonic n : ℝ))^(-((t : ℝ)+β+2)) = ((harmonic n : ℝ))⁻¹*((harmonic n : ℝ))^(-((t : ℝ)+β+1)) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hH₀]
    congr 1
    ring
  rw [e]
  calc G*(((harmonic n : ℝ))⁻¹*((harmonic n : ℝ))^(-((t : ℝ)+β+1))) = G/D*((harmonic n : ℝ))⁻¹*(D*((harmonic n : ℝ))^(-((t : ℝ)+β+1))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

end NonparametricBayes.ConcentrationRatio
end
