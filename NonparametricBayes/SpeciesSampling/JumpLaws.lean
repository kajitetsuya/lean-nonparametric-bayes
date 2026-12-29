/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.NormalizedMeasures
public import NonparametricBayes.SpeciesSampling.PoissonTilt
public import NonparametricBayes.SpeciesSampling.WeightedKernels
public import NonparametricBayes.SpeciesSampling.PathWeights
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Laws of the jumps and of the mixing variable in the posterior
GV (2017), Theorem 14.56, p. 483. For λ > 0, the intensity is multiplied by exp(-λs). A location that is observed m times has a jump with density proportional to s^m exp(-λs). The normalizing constants of the jump laws are finite at almost every location if the total mass of the random measure is finite.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.JumpLaws
open FinitePoisson PoissonPicks NormalizedMeasures PoissonTilt WeightedKernels

theorem expNeg_coe (x : ℝ≥0) : expNeg x = ENNReal.ofReal (Real.exp (-x)) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  exact expNeg_ofReal x.2

/-- The gamma integral at a positive finite mass. -/
theorem lintegral_restrict_volume_eq_factorial {n : ℕ} (hn : 0 < n) {T : ℝ≥0∞} (h₀ : T ≠ 0)
    (h₁ : T ≠ ⊤) :
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (l^(n-1))*expNeg (ENNReal.ofReal l*T) = ((n-1).factorial : ℝ≥0∞)*T⁻¹^n := by
  lift T to ℝ≥0 using h₁
  have hT : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr fun h => h₀ (by rw [h]; rfl))
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have e₁ : ∀ l ∈ Ioi (0 : ℝ), ENNReal.ofReal (l^(n-1))*expNeg (ENNReal.ofReal l*T) = ENNReal.ofReal (l^((n : ℝ)-1)*Real.exp (-(T*l))) := by
    intro l hl
    have hl' : (0 : ℝ) < l := hl
    rw [← ENNReal.ofReal_coe_nnreal (p := T),← ENNReal.ofReal_mul hl'.le,expNeg_ofReal (mul_nonneg hl'.le hT.le),← ENNReal.ofReal_mul (pow_nonneg hl'.le _)]
    have h₂ : (n : ℝ)-1 = ((n-1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn,Nat.cast_one]
    rw [h₂,Real.rpow_natCast,mul_comm l]
  rw [setLIntegral_congr_fun measurableSet_Ioi e₁]
  have h₃ := Real.integral_rpow_mul_exp_neg_mul_Ioi hn' hT
  have h₄ : IntegrableOn (fun l : ℝ => l^((n : ℝ)-1)*Real.exp (-(T*l))) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at h₃
    have h₅ : 0 < (1/(T : ℝ))^(n : ℝ)*Real.Gamma n := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hn')
    exact h₅.ne h₃
  rw [← ofReal_integral_eq_lintegral_ofReal h₄ ((ae_restrict_mem measurableSet_Ioi).mono fun l hl => mul_nonneg (Real.rpow_nonneg (le_of_lt hl) _) (Real.exp_pos _).le),h₃]
  have h₆ : Real.Gamma n = (n-1).factorial := by
    have h := Real.Gamma_nat_eq_factorial (n-1)
    rwa [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn] at h
  rw [h₆,Real.rpow_natCast,mul_comm,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by positivity),one_div,ENNReal.ofReal_inv_of_pos hT,ENNReal.ofReal_coe_nnreal]

/-- The weight s^m exp(-λs) is bounded by a multiple of 1-exp(-λs/2). -/
theorem pow_mul_expNeg_le {l : ℝ} (hl : 0 < l) (m : ℕ) (s : ℝ≥0) :
    (s : ℝ≥0∞)^(m+1)*expNeg (ENNReal.ofReal l*s) ≤ ENNReal.ofReal (m.factorial/(l/2)^(m+1))*(1-expNeg (ENNReal.ofReal (l/2)*s)) := by
  have hm : 0 < l/2 := half_pos hl
  let y : ℝ := l/2*s
  have hy : 0 ≤ y := mul_nonneg hm.le (NNReal.coe_nonneg s)
  have h₁ : y^m/(m.factorial : ℝ) ≤ Real.exp y := Real.pow_div_factorial_le_exp _ hy _
  have h₂ : y+1 ≤ Real.exp y := Real.add_one_le_exp y
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have e₁ : (s : ℝ≥0∞)^(m+1)*expNeg (ENNReal.ofReal l*s) = ENNReal.ofReal ((s : ℝ)^(m+1)*Real.exp (-(l*s))) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := s),← ENNReal.ofReal_mul hl.le,expNeg_ofReal (mul_nonneg hl.le (NNReal.coe_nonneg s)),← ENNReal.ofReal_pow (NNReal.coe_nonneg s),← ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg s) _)]
  have e₂ : 1-expNeg (ENNReal.ofReal (l/2)*s) = ENNReal.ofReal (1-Real.exp (-y)) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := s),← ENNReal.ofReal_mul hm.le,expNeg_ofReal hy,ENNReal.ofReal_sub _ (Real.exp_pos _).le,ENNReal.ofReal_one]
  rw [e₁,e₂,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₃ : Real.exp (-(l*s)) = Real.exp (-y)*Real.exp (-y) := by
    rw [← Real.exp_add]
    congr 1
    simp only [y]
    ring
  have h₄ : (s : ℝ)^(m+1) = y^m*y/(l/2)^(m+1) := by
    rw [← pow_succ,eq_div_iff (by positivity),← mul_pow]
    congr 1
    simp only [y]
    ring
  have h₅ : y^m*Real.exp (-y) ≤ m.factorial := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hf] at h₁
    linarith
  have h₆ : y*Real.exp (-y) ≤ 1-Real.exp (-y) := by
    have h₇ : Real.exp y*Real.exp (-y) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    nlinarith [Real.exp_pos (-y)]
  rw [h₃,h₄]
  have h₈ : y^m*Real.exp (-y)*(y*Real.exp (-y)) ≤ m.factorial*(1-Real.exp (-y)) := mul_le_mul h₅ h₆ (mul_nonneg hy (Real.exp_pos _).le) hf.le
  calc y^m*y/(l/2)^(m+1)*(Real.exp (-y)*Real.exp (-y)) = y^m*Real.exp (-y)*(y*Real.exp (-y))/(l/2)^(m+1) := by ring
    _ ≤ m.factorial*(1-Real.exp (-y))/(l/2)^(m+1) := div_le_div_of_nonneg_right h₈ (by positivity)
    _ = m.factorial/(l/2)^(m+1)*(1-Real.exp (-y)) := by ring

variable {S : Type*} [MeasurableSpace S]

/-- The exponent λs at a marked point. -/
def scale (l : ℝ) (z : S × ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal l*z.2

theorem measurable_scale₂ : Measurable fun p : ℝ × (S × ℝ≥0) => scale p.1 p.2 := (ENNReal.measurable_ofReal.comp measurable_fst).mul (measurable_coe_nnreal_ennreal.comp measurable_snd.snd)

theorem measurable_scale (l : ℝ) : Measurable (scale (S := S) l) := measurable_scale₂.comp measurable_prodMk_left

theorem lintegral_scale (l : ℝ) (N : Measure (S × ℝ≥0)) : ∫⁻ z, scale l z ∂N = ENNReal.ofReal l*total N := lintegral_const_mul _ measurable_jump.coe_nnreal_ennreal

/-- The function ψ, the exponent of the transform of the total mass. -/
def cumulant (ν : Measure (S × ℝ≥0)) (l : ℝ) : ℝ≥0∞ := exponent ν (scale l)

theorem measurable_cumulant (ν : Measure (S × ℝ≥0)) [SFinite ν] : Measurable (cumulant ν) := by
  have h : Measurable fun p : ℝ × (S × ℝ≥0) => 1-expNeg (scale p.1 p.2) := measurable_const.sub (measurable_expNeg.comp measurable_scale₂)
  exact h.lintegral_prod_right'

/-- The exponent is finite if the total mass is finite. -/
theorem cumulant_ne_top {ν : Measure (S × ℝ≥0)} [SFinite ν] (h : ∀ᵐ N ∂PoissonProcess.law ν, total N ≠ ⊤) (l : ℝ) : cumulant ν l ≠ ⊤ := by
  intro h₁
  have h₂ : ∫⁻ N, expNeg (∫⁻ z, scale l z ∂N) ∂PoissonProcess.law ν = 0 := by
    rw [PoissonProcess.lintegral_law_eq_expNeg ν (measurable_scale l)]
    change expNeg (cumulant ν l) = 0
    rw [h₁,expNeg_top]
  have h₃ : Measurable fun N : Measure (S × ℝ≥0) => expNeg (∫⁻ z, scale l z ∂N) := measurable_expNeg.comp (Measure.measurable_lintegral (measurable_scale l))
  have h₄ : ∀ᵐ N ∂PoissonProcess.law ν, False := by
    filter_upwards [(lintegral_eq_zero_iff h₃).mp h₂,h] with N hN hN'
    refine expNeg_ne_zero ?_ hN
    rw [lintegral_scale]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN'
  exact (h₄.exists).elim fun _ h => h

/-- The Poisson random measure with the intensity exp(-λs)ν, as a function of λ. -/
def tiltedKernel (ν : Measure (S × ℝ≥0)) [SFinite ν] (h : ∀ᵐ N ∂PoissonProcess.law ν, total N ≠ ⊤) : Kernel ℝ (Measure (S × ℝ≥0)) where
  toFun l := PoissonProcess.law (tilted ν (scale l))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h₁ (l : ℝ) : PoissonProcess.law (tilted ν (scale l)) A = (expNeg (cumulant ν l))⁻¹*∫⁻ N, expNeg (ENNReal.ofReal l*total N)*A.indicator 1 N ∂PoissonProcess.law ν := by
      have h₂ :=
          lintegral_law_eq_expNeg (ν := ν) (measurable_scale l) (H := A.indicator 1)
            (measurable_one.indicator hA)
      simp_rw [lintegral_scale] at h₂
      rw [h₂,← mul_assoc]
      change _ = (expNeg (cumulant ν l))⁻¹*expNeg (cumulant ν l)*_
      rw [ENNReal.inv_mul_cancel (expNeg_ne_zero (cumulant_ne_top h l)) (expNeg_ne_top _),one_mul,lintegral_indicator_one hA]
    simp_rw [h₁]
    refine (measurable_expNeg.comp (measurable_cumulant ν)).inv.mul ?_
    have h₃ : Measurable fun p : ℝ × Measure (S × ℝ≥0) => expNeg (ENNReal.ofReal p.1*total p.2)*A.indicator (1 : Measure (S × ℝ≥0) → ℝ≥0∞) p.2 :=
      (measurable_expNeg.comp ((ENNReal.measurable_ofReal.comp measurable_fst).mul ((measurable_size measurable_jump).comp measurable_snd))).mul ((measurable_one.indicator hA).comp measurable_snd)
    exact h₃.lintegral_prod_right'

instance (ν : Measure (S × ℝ≥0)) [SFinite ν] (h : ∀ᵐ N ∂PoissonProcess.law ν, total N ≠ ⊤) : IsMarkovKernel (tiltedKernel ν h) := ⟨fun l => inferInstanceAs (IsProbabilityMeasure (PoissonProcess.law (tilted ν (scale l))))⟩

/-- The weight s^m exp(-λs) of a jump at a location that is observed m times. -/
def jumpWeight (m : ℕ) (p : (ℝ × S) × ℝ≥0) : ℝ≥0∞ := (p.2 : ℝ≥0∞)^m*expNeg (ENNReal.ofReal p.1.1*p.2)

theorem measurable_jumpWeight (m : ℕ) : Measurable (jumpWeight (S := S) m) :=
  ((measurable_coe_nnreal_ennreal.comp measurable_snd).pow_const m).mul (measurable_expNeg.comp ((ENNReal.measurable_ofReal.comp measurable_fst.fst).mul (measurable_coe_nnreal_ennreal.comp measurable_snd)))

/-- The integral of s^m exp(-λs) with respect to the jump intensity at a location. -/
def jumpMass (ρ : Kernel S ℝ≥0) (m : ℕ) (p : ℝ × S) : ℝ≥0∞ := mass (ρ.comap Prod.snd measurable_snd) (jumpWeight m) p

theorem measurable_jumpMass (ρ : Kernel S ℝ≥0) [IsSFiniteKernel ρ] (m : ℕ) : Measurable (jumpMass ρ m) := measurable_mass _ (measurable_jumpWeight m)

/-- The law of the jump at a location that is observed m times, with density proportional to s^m exp(-λs). -/
def jumpKernel (ρ : Kernel S ℝ≥0) [IsSFiniteKernel ρ] (m : ℕ) : Kernel (ℝ × S) ℝ≥0 := normalized (ρ.comap Prod.snd measurable_snd) (measurable_jumpWeight m) 0

instance (ρ : Kernel S ℝ≥0) [IsSFiniteKernel ρ] (m : ℕ) : IsMarkovKernel (jumpKernel ρ m) := by unfold jumpKernel; infer_instance

/-- The normalizing constants of the jump laws are finite at almost every location. -/
theorem jumpMass_ne_top {α : Measure S} [SFinite α] {ρ : Kernel S ℝ≥0} [IsSFiniteKernel ρ] (h : ∀ᵐ N ∂PoissonProcess.law (α ⊗ₘ ρ), total N ≠ ⊤) {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 0 < m) : ∀ᵐ x ∂α, jumpMass ρ m (l,x) ≠ ⊤ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h₁ : Measurable fun x => jumpMass ρ (k+1) (l,x) := (measurable_jumpMass ρ _).comp measurable_prodMk_left
  have h₂ : Measurable fun z : S × ℝ≥0 => (z.2 : ℝ≥0∞)^(k+1)*expNeg (scale l z) := (measurable_jump.coe_nnreal_ennreal.pow_const _).mul (measurable_expNeg.comp (measurable_scale l))
  have h₃ : ∫⁻ x, jumpMass ρ (k+1) (l,x) ∂α = ∫⁻ z, (z.2 : ℝ≥0∞)^(k+1)*expNeg (scale l z) ∂(α ⊗ₘ ρ) := (Measure.lintegral_compProd h₂).symm
  have h₄ : ∫⁻ x, jumpMass ρ (k+1) (l,x) ∂α ≠ ⊤ := by
    rw [h₃]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun z : S × ℝ≥0 => pow_mul_expNeg_le hl k z.2)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cumulant_ne_top h (l/2))
  exact (ae_lt_top h₁ h₄).mono fun x hx => hx.ne

end NonparametricBayes.JumpLaws
