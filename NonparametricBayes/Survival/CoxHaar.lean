/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxFamily
public import NonparametricBayes.Survival.HazardBounds

/-! # Haar functions in the Cox model
A bound for the exponent of the change of variables in the least favorable direction of a Haar function of level k, at the points √(k+1) and -√(k+1). The vector part of the direction is bounded uniformly in the Haar function. The bound is not asymptotic. It is the case of the bounds in Ning and Castillo, arXiv:2205.12489v3, that Theorem 2 needs.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.CoxHaar
open DyadicMean HaarDensity HaarBias HazardExpansion HazardLaplace HazardPath HazardBounds CoxExpansion CoxPairing CoxFunctional CoxDirection CoxMarginal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {M : Moments V} {C m L F H c δ ε S κ : ℝ} {l₀ l b : ℝ → ℝ} {θ₀ θ a u : V} {n J : ℕ} {w : List Bool}

theorem integral_haar_square (w : List Bool) : ∫ x, haar w x^2 ∂unit = 1 := by
  simp only [sq_haar_eq]
  rw [unit,integral_const_mul,setIntegral_indicator (measurableSet_wordCell w),inter_eq_self_of_subset_right wordCell_subset]
  have h₁ : ∫ x in wordCell w, (1 : ℝ → ℝ) x = ((2 : ℝ)^w.length)⁻¹ := by
    rw [← volume_wordCell_eq w]
    simp
  rw [h₁]
  exact mul_inv_cancel₀ (by positivity)

/-- A bound for the mixed information. -/
theorem abs_mixed_le (h : Smooth M C m L) (hp₀ : ∀ x, 0 ≤ l₀ x) (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F)
    (hi : Integrable b unit) (u : V) : |mixed l₀ M b u| ≤ F*(C*‖u‖*m⁻¹)*∫ x, |b x| ∂unit := by
  have hF₀ : 0 ≤ F := (hp₀ 1).trans (hF 1 ⟨one_pos,le_rfl⟩)
  rw [mixed,← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := fun x => l₀ x*(b x*(M.one u x/M.zero x))) (hi.abs.const_mul _) (ae_unit fun x hx => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hp₀ x)]
  calc l₀ x*(abs (b x)*abs (M.one u x/M.zero x)) ≤ F*(abs (b x)*(C*‖u‖*m⁻¹)) :=
         mul_le_mul (hF x hx) (mul_le_mul_of_nonneg_left (h.one_quotient_le u hx) (abs_nonneg _))
           (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hF₀
    _ = _ := by ring

/-- The vector part of a direction is bounded by the integral of the function. -/
theorem vector_le (h : Smooth M C m L) (hp₀ : ∀ x, 0 ≤ l₀ x) (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F)
    (hκ : 0 < κ) (hI : ∀ a, κ*‖a‖^2 ≤ efficient l₀ M a a) (hi : Integrable b unit)
      (ha : ∀ u, efficient l₀ M u a = -mixed l₀ M b u) : ‖a‖ ≤ F*C*m⁻¹/κ*∫ x, |b x| ∂unit := by
  have h₁ := hI a
  have h₂ := (abs_le.mp (abs_mixed_le h hp₀ hF hi a)).1
  rw [ha] at h₁
  have h₃ : κ*‖a‖^2 ≤ F*C*m⁻¹*(∫ x, |b x| ∂unit)*‖a‖ := by linarith
  have hT : 0 ≤ F*C*m⁻¹*∫ x, |b x| ∂unit := by
    have := h.bound_nonneg
    have := h.lower_pos
    have : 0 ≤ F := (hp₀ 1).trans (hF 1 ⟨one_pos,le_rfl⟩)
    have : 0 ≤ ∫ x, |b x| ∂unit := integral_nonneg fun x => abs_nonneg _
    positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hκ]
  rcases (norm_nonneg a).eq_or_lt with h₄ | h₄
  · rw [← h₄,zero_mul]
    exact hT
  · refine le_of_mul_le_mul_right ?_ h₄
    linarith

/-- The size of the function part. -/
def slopeConstant (C m H : ℝ) : ℝ := (1+C*H)*m⁻¹

/-- The size of a direction. -/
def directionConstant (C m H c : ℝ) : ℝ := H*(1+c)+slopeConstant C m H

/-- The constant of the quadratic term. -/
def quadraticConstant (θ₀ : V) (C m F H c S : ℝ) : ℝ := Real.exp (S*(H*c+slopeConstant C m H))*(linkBound θ₀ c*(2*(H*c)^2*(F+1)+2*((F+1)*(2*(m⁻¹)^2*(1+(C*H)^2)))))

/-- The rate of the linear term. It tends to zero, also after multiplication with the number of the levels, under the conditions on the rates. -/
def linearRate (θ₀ : V) (C m L F H c δ : ℝ) (n J : ℕ) (ε : ℝ) : ℝ :=
  √(n : ℝ)*ε*((2 : ℝ)^J)⁻¹*(((1+C*H)*(L/m^2)+L*H*m⁻¹)*C*(1+F))+ε*(δ*directionConstant C m H c*(1+F))+√(n : ℝ)*ε^2*(linkBound θ₀ c*directionConstant C m H c*(c+c^2*F))

/-- The functional of a Haar function with the centering by the projected direction. -/
def projectedValue {n : ℕ} (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (J : ℕ) (d : Fin n → ℝ × Bool × V) (b : ℝ → ℝ) (a θ : V) (l : ℝ → ℝ) : ℝ := √(n : ℝ)*functional θ₀ l₀ 0 b θ l-coxScore unit θ₀ l₀ d a (projection J M a b)

theorem slopeConstant_nonneg (hC : 0 ≤ C) (hm : 0 < m) (hH : 0 ≤ H) : 0 ≤ slopeConstant C m H := by
  unfold slopeConstant
  positivity

theorem one_le_root (k : ℕ) : (1 : ℝ) ≤ (√2)^k := one_le_pow₀ (Real.one_le_sqrt.mpr one_le_two)

/-- The size of the projected direction of a Haar function. -/
theorem abs_projection_le_abs_haar (h : Smooth M C m L) (hw : w.length < J) (hH : ‖a‖ ≤ H) (x : ℝ) :
    |projection J M a (haar w) x| ≤ (|haar w x|+C*H)*m⁻¹ := by
  have := h.bound_nonneg
  have hm := h.lower_pos
  refine (h.projection_abs_le ((haar_isStep w).mono hw) x).trans ?_
  gcongr

theorem haar_projection_le (h : Smooth M C m L) (hw : w.length < J) (hH : ‖a‖ ≤ H) (x : ℝ) : |projection J M a (haar w) x| ≤ (√2)^w.length*slopeConstant C m H := by
  have hC := h.bound_nonneg
  have hm := h.lower_pos
  have hH₀ := (norm_nonneg a).trans hH
  have p := one_le_root w.length
  refine (abs_projection_le_abs_haar h hw hH x).trans ?_
  rw [slopeConstant,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr hm).le
  have := abs_haar_le_sqrt w x
  nlinarith [mul_nonneg hC hH₀]

/-- The integral of the squared direction against a bounded hazard rate. -/
theorem haar_energy_le (h : Smooth M C m L) (hw : w.length < J) (hH : ‖a‖ ≤ H) (hF : 0 ≤ F)
    (hp : ∀ x, 0 ≤ l x) (hl : ∀ x ∈ Ioc (0 : ℝ) 1, l x ≤ F+1) : ∫ x,
      l x*projection J M a (haar w) x^2 ∂unit ≤ (F+1)*(2*(m⁻¹)^2*(1+(C*H)^2)) := by
  have hm := h.lower_pos
  have i₁ : Integrable (fun x => haar w x^2) unit := by
    refine Integrable.of_bound ((haar_isStep w).measurable.pow_const 2).aestronglyMeasurable (((√2)^w.length)^2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_haar_le_sqrt w x) 2
  have i₂ : Integrable (fun _ : ℝ => (C*H)^2) unit := integrable_const _
  have i₃ : Integrable (fun x => (F+1)*(2*(m⁻¹)^2*(haar w x^2+(C*H)^2))) unit := ((i₁.add i₂).const_mul _).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hp x) (sq_nonneg _)) i₃ (ae_unit fun x hx => ?_)).trans (le_of_eq ?_)
  · have h₁ : projection J M a (haar w) x^2 ≤ 2*(m⁻¹)^2*(haar w x^2+(C*H)^2) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (abs_projection_le_abs_haar h hw hH x) 2).trans ?_
      rw [mul_pow,← sq_abs (haar w x)]
      nlinarith [mul_nonneg (sq_nonneg (m⁻¹)) (sq_nonneg (|haar w x|-C*H))]
    exact mul_le_mul (hl x hx) h₁ (sq_nonneg _) (by linarith)
  · rw [integral_const_mul,integral_const_mul,integral_add i₁ i₂,integral_haar_square,integral_const]
    simp [unit]

/-- The bound for the exponent, with given bounds for the linear terms. -/
theorem projectedValue_add_coxLik_le_coxLik {D₁ D₀ : ℝ} {d : Fin n → ℝ × Bool × V} (hn : 0 < n)
    (h : Smooth M C m L) (hc : 0 ≤ c) (hz : ∀ i, ‖(d i).2.2‖ ≤ c) (hd : Close θ₀ d M δ) (hδ : 0 ≤ δ)
      (hl : Integrable l unit) (hp : ∀ x, 0 < l x) (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x)
        (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F) (hu : ‖θ-θ₀‖ ≤ ε) (hε : ε ≤ 1)
          (h₁ : ∫ x, |l x-l₀ x| ∂unit ≤ ε) (h₂ : ∀ x ∈ Ioc (0 : ℝ) 1, l x ≤ F+1)
    (hS : 0 ≤ S) (hJ : (J : ℝ)*2^J ≤ S^2*n) (hw : w.length < J) (hH : ‖a‖ ≤ H) (ha : ∀ u, efficient l₀ M u a = -mixed l₀ M (haar w) u) (hD₁ : mass unit (‖a‖*(1+c)) (projection J M a (haar w)) (fun x => |l x-l₀ x|) ≤ D₁) (hD₀ : mass unit (‖a‖*(1+c)) (projection J M a (haar w)) l₀ ≤ D₀) {t : ℝ} (ht : |t| = √(w.length+1 : ℝ)) :
    t*projectedValue θ₀ l₀ M J d (haar w) a θ l+coxLik unit d θ l ≤ coxLik unit d (θ-(t/√(n : ℝ)) • a) (tilt l (projection J M a (haar w)) (t/√(n : ℝ)))+(quadraticConstant θ₀ C m F H c S*(w.length+1)+√(w.length+1 : ℝ)*(√(n : ℝ)*((√2)^w.length*((1+C*H)*(L/m^2)+L*H*m⁻¹)*((2 : ℝ)^J)⁻¹*C*(ε*(1+F)))+linearError n θ₀ c δ ε D₁ D₀)) := by
  have hC := h.bound_nonneg
  have hL := h.constant_nonneg
  have hm := h.lower_pos
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hu
  have hH₀ : 0 ≤ H := (norm_nonneg a).trans hH
  have hF₀ : 0 ≤ F := (hp₀ 1).trans (hF 1 ⟨one_pos,le_rfl⟩)
  have hG := slopeConstant_nonneg hC hm hH₀
  have hU : 0 ≤ directionConstant C m H c := by unfold directionConstant; positivity
  have hW : 0 ≤ linkBound θ₀ c := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  set g := projection J M a (haar w)
  set p : ℝ := (√2)^w.length
  have hp₁ : 1 ≤ p := one_le_root _
  have hp₂ : 0 ≤ p := zero_le_one.trans hp₁
  have mg : Measurable g := measurable_projection
  have bg : ∀ x, |g x| ≤ p*slopeConstant C m H := haar_projection_le h hw hH
  have hs : IsStep J (haar w) := (haar_isStep w).mono hw
  have hk : Integrable (fun x => l x-l₀ x) unit := hl.sub hl₀
  have one : ∫ _ : ℝ, (1 : ℝ) ∂unit = 1 := by simp [unit]
  have ic (q : ℝ) : Integrable (fun _ : ℝ => q) unit := integrable_const q
  have hI₀ : 0 ≤ ∫ x, l₀ x ∂unit := integral_nonneg hp₀
  have hI₁ : ∫ x, l₀ x ∂unit ≤ F := by
    refine (integral_mono_ae hl₀ (ic F) (ae_unit hF)).trans (le_of_eq ?_)
    simp [unit]
  have hI₂ : ∫ x, l x ∂unit ≤ F+1 := by
    refine (integral_mono_ae hl (ic (F+1)) (ae_unit h₂)).trans (le_of_eq ?_)
    simp [unit]
  have hI₃ : 0 ≤ ∫ x, l x ∂unit := integral_nonneg fun x => (hp x).le
  -- the error of the functional
  have hT : |functional θ₀ l₀ 0 (haar w) θ l-pairing unit l₀ M (θ-θ₀) (fun x => l x-l₀ x) a g| ≤ p*((1+C*H)*(L/m^2)+L*H*m⁻¹)*((2 : ℝ)^J)⁻¹*C*(ε*(1+F)) := by
    have k := h.projection_pairing_le (u := θ-θ₀) (a := a) hk hl₀ hp₀ hs (abs_haar_le_sqrt w)
    rw [ha,neg_add_cancel,add_zero] at k
    have e : functional θ₀ l₀ 0 (haar w) θ l = ∫ x, (l x-l₀ x)*haar w x ∂unit := by rw [functional,inner_zero_left,zero_add]
    rw [e]
    refine k.trans ?_
    have k₁ : (p+C*‖a‖)*(L/m^2)+L*‖a‖*m⁻¹ ≤ p*((1+C*H)*(L/m^2)+L*H*m⁻¹) := by
      have q₁ : p+C*‖a‖ ≤ p*(1+C*H) := by nlinarith [mul_le_mul_of_nonneg_left hH hC,mul_nonneg hC hH₀]
      have q₂ : L*‖a‖*m⁻¹ ≤ p*(L*H*m⁻¹) := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hL) (inv_pos.mpr hm).le).trans (le_mul_of_one_le_left (by positivity) hp₁)
      have q₃ := mul_le_mul_of_nonneg_right q₁ (by positivity : 0 ≤ L/m^2)
      linarith
    have k₂ : ∫ x, |l x-l₀ x| ∂unit+‖θ-θ₀‖*∫ x, l₀ x ∂unit ≤ ε*(1+F) := by
      have := mul_le_mul hu hI₁ hI₀ hε₀
      linarith
    have k₃ : 0 ≤ ∫ x, |l x-l₀ x| ∂unit+‖θ-θ₀‖*∫ x, l₀ x ∂unit := add_nonneg (integral_nonneg fun x => abs_nonneg _) (mul_nonneg (norm_nonneg _) hI₀)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k₁ (by positivity)) hC) k₂ k₃ (by positivity)
  have k := cox_le (a := a) hn hc hz h.toBounded hd hδ hl hp hl₀ hp₀ mg bg hu hε hT t
  have hlin : linearError n θ₀ c δ ε (mass unit (‖a‖*(1+c)) g fun x => |l x-l₀ x|) (mass unit (‖a‖*(1+c)) g l₀) ≤ linearError n θ₀ c δ ε D₁ D₀ := by
    unfold linearError
    gcongr
  -- the quadratic term
  have t₁ : t^2 = w.length+1 := by rw [← sq_abs,ht,Real.sq_sqrt (by positivity)]
  have t₂ : abs t*(‖a‖*c+p*slopeConstant C m H)/√(n : ℝ) ≤ S*(H*c+slopeConstant C m H) := by
    have q₁ : abs t*p ≤ S*√(n : ℝ) := by
      refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hS hr.le) |>.2
      rw [mul_pow,mul_pow,sq_abs,t₁,Real.sq_sqrt (Nat.cast_nonneg n),← pow_mul,mul_comm w.length 2,pow_mul,Real.sq_sqrt zero_le_two]
      refine le_trans (mul_le_mul ?_ (pow_le_pow_right₀ one_le_two hw.le) (by positivity) (Nat.cast_nonneg J)) hJ
      exact_mod_cast hw
    have q₂ : ‖a‖*c+p*slopeConstant C m H ≤ p*(H*c+slopeConstant C m H) := by
      have : ‖a‖*c ≤ p*(H*c) := (mul_le_mul_of_nonneg_right hH hc).trans (le_mul_of_one_le_left (by positivity) hp₁)
      linarith
    rw [div_le_iff₀ hr]
    calc abs t*(‖a‖*c+p*slopeConstant C m H) ≤ abs t*(p*(H*c+slopeConstant C m H)) := mul_le_mul_of_nonneg_left q₂ (abs_nonneg t)
      _ = abs t*p*(H*c+slopeConstant C m H) := by ring
      _ ≤ S*√(n : ℝ)*(H*c+slopeConstant C m H) := mul_le_mul_of_nonneg_right q₁ (by positivity)
      _ = _ := by ring
  have hen := haar_energy_le h hw hH hF₀ (fun x => (hp x).le) h₂
  have hen₀ : 0 ≤ ∫ x, l x*g x^2 ∂unit := integral_nonneg fun x => mul_nonneg (hp x).le (sq_nonneg _)
  have hq : t^2*Real.exp (abs t*(‖a‖*c+p*slopeConstant C m H)/√(n : ℝ))*(linkBound θ₀ c*(2*(‖a‖*c)^2*(∫ x, l x ∂unit)+2*∫ x, l x*g x^2 ∂unit)) ≤ quadraticConstant θ₀ C m F H c S*(w.length+1) := by
    have q₁ : 2*(‖a‖*c)^2*(∫ x, l x ∂unit)+2*∫ x, l x*g x^2 ∂unit ≤ 2*(H*c)^2*(F+1)+2*((F+1)*(2*(m⁻¹)^2*(1+(C*H)^2))) := by gcongr
    have q₂ : 0 ≤ 2*(‖a‖*c)^2*(∫ x, l x ∂unit)+2*∫ x, l x*g x^2 ∂unit := by positivity
    rw [t₁,quadraticConstant]
    calc _ ≤ ((w.length : ℝ)+1)*Real.exp (S*(H*c+slopeConstant C m H))*(linkBound θ₀ c*(2*(H*c)^2*(F+1)+2*((F+1)*(2*(m⁻¹)^2*(1+(C*H)^2))))) := mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr t₂) (by positivity)) (mul_le_mul_of_nonneg_left q₁ hW) (mul_nonneg hW q₂) (by positivity)
      _ = _ := by ring
  refine (show t*projectedValue θ₀ l₀ M J d (haar w) a θ l+coxLik unit d θ l ≤ _ from k).trans (add_le_add le_rfl ?_)
  rw [ht] at hq ⊢
  have hlin' := mul_le_mul_of_nonneg_left (add_le_add (le_refl (√(n : ℝ)*(p*((1+C*H)*(L/m^2)+L*H*m⁻¹)*((2 : ℝ)^J)⁻¹*C*(ε*(1+F))))) hlin) (Real.sqrt_nonneg (w.length+1 : ℝ))
  linarith

/-- The bound for the exponent. -/
theorem haar_le {d : Fin n → ℝ × Bool × V} (hn : 0 < n) (h : Smooth M C m L) (hc : 0 ≤ c) (hz : ∀ i, ‖(d i).2.2‖ ≤ c) (hd : Close θ₀ d M δ) (hδ : 0 ≤ δ) (hl : Integrable l unit) (hp : ∀ x, 0 < l x) (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x) (hF : ∀ x ∈ Ioc (0 : ℝ) 1, l₀ x ≤ F) (hu : ‖θ-θ₀‖ ≤ ε) (hε : ε ≤ 1) (h₁ : ∫ x, |l x-l₀ x| ∂unit ≤ ε) (h₂ : ∀ x ∈ Ioc (0 : ℝ) 1, l x ≤ F+1)
    (hS : 0 ≤ S) (hJ : (J : ℝ)*2^J ≤ S^2*n) (hw : w.length < J) (hH : ‖a‖ ≤ H) (ha : ∀ u, efficient l₀ M u a = -mixed l₀ M (haar w) u) {t : ℝ} (ht : |t| = √(w.length+1 : ℝ)) :
    t*projectedValue θ₀ l₀ M J d (haar w) a θ l+coxLik unit d θ l ≤ coxLik unit d (θ-(t/√(n : ℝ)) • a) (tilt l (projection J M a (haar w)) (t/√(n : ℝ)))+(quadraticConstant θ₀ C m F H c S*(w.length+1)+√(w.length+1 : ℝ)*(linearRate θ₀ C m L F H c δ n J ε*(√2)^w.length)) := by
  have hC := h.bound_nonneg
  have hm := h.lower_pos
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hu
  have hH₀ : 0 ≤ H := (norm_nonneg a).trans hH
  have hF₀ : 0 ≤ F := (hp₀ 1).trans (hF 1 ⟨one_pos,le_rfl⟩)
  have hG := slopeConstant_nonneg hC hm hH₀
  set g := projection J M a (haar w)
  set p : ℝ := (√2)^w.length
  have hp₁ : 1 ≤ p := one_le_root _
  have mg : Measurable g := measurable_projection
  have bg : ∀ x, |g x| ≤ p*slopeConstant C m H := haar_projection_le h hw hH
  have hk : Integrable (fun x => l x-l₀ x) unit := hl.sub hl₀
  have hI₀ : 0 ≤ ∫ x, l₀ x ∂unit := integral_nonneg hp₀
  have hI₁ : ∫ x, l₀ x ∂unit ≤ F := by
    refine (integral_mono_ae hl₀ (integrable_const F) (ae_unit hF)).trans (le_of_eq ?_)
    simp [unit]
  -- the sizes of the direction
  have hs₁ : ‖a‖*(1+c)+p*slopeConstant C m H ≤ p*directionConstant C m H c := by
    have q₁ : ‖a‖*(1+c) ≤ p*(H*(1+c)) := (mul_le_mul_of_nonneg_right hH (by linarith)).trans (le_mul_of_one_le_left (by positivity) hp₁)
    rw [directionConstant]
    linarith
  have hU : 0 ≤ directionConstant C m H c := by unfold directionConstant; positivity
  have hD₁ : mass unit (‖a‖*(1+c)) g (fun x => |l x-l₀ x|) ≤ p*directionConstant C m H c*ε := (mass_le hk.abs (fun _ => abs_nonneg _) mg bg _).trans (mul_le_mul hs₁ h₁ (integral_nonneg fun x => abs_nonneg _) (by positivity))
  have hD₀ : mass unit (‖a‖*(1+c)) g l₀ ≤ p*directionConstant C m H c*F := (mass_le hl₀ hp₀ mg bg _).trans (mul_le_mul hs₁ hI₁ hI₀ (by positivity))
  have elin : √(n : ℝ)*(p*((1+C*H)*(L/m^2)+L*H*m⁻¹)*((2 : ℝ)^J)⁻¹*C*(ε*(1+F)))+linearError n θ₀ c δ ε (p*directionConstant C m H c*ε) (p*directionConstant C m H c*F) = linearRate θ₀ C m L F H c δ n J ε*p := by
    rw [linearError,linearRate,linkBound]
    ring
  refine (projectedValue_add_coxLik_le_coxLik hn h hc hz hd hδ hl hp hl₀ hp₀ hF hu hε h₁ h₂ hS hJ hw
      hH ha hD₁ hD₀ ht).trans (le_of_eq ?_)
  rw [elin]

end NonparametricBayes.CoxHaar
end
