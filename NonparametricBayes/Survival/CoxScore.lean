/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxPairing
public import NonparametricBayes.Survival.HazardScore
public import NonparametricBayes.Survival.SumBounds

/-! # The law of the score of the Cox model
The score W_n(a,g) of Ning and Castillo, arXiv:2205.12489v3, (7), p. 8 of the PDF, is a normalized sum of independent centered random variables. The law of one observation enters only through the compensator of the failures: the mean of G(Z,Y) over the failures is the mean of the integral of G(Z,·) exp⟨θ₀,Z⟩ λ₀ up to the observed time. The second moment has a bound by integrals of the direction against the baseline hazard rate.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes.CoxScore
open HazardExpansion HazardLaplace CoxExpansion CoxPairing SumBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- The compensator of the failures in the Cox model. -/
def Compensated (P : Measure (ℝ × Bool × V)) (ν : Measure ℝ) (θ₀ : V) (l₀ : ℝ → ℝ) : Prop :=
  ∀ G : V → ℝ → ℝ≥0∞, Measurable (Function.uncurry G) → ∫⁻ z, (if z.2.1 = true then G z.2.2 z.1 else 0) ∂P = ∫⁻ z, (∫⁻ x in Iic z.1, ENNReal.ofReal (link θ₀ z.2.2*l₀ x)*G z.2.2 x ∂ν) ∂P

/-- The score of one observation. -/
def term (ν : Measure ℝ) (θ₀ : V) (l₀ : ℝ → ℝ) (a : V) (g : ℝ → ℝ) (z : ℝ × Bool × V) : ℝ := (if z.2.1 = true then joint a g z.2.2 z.1 else 0)-link θ₀ z.2.2*∫ x in Iic z.1, l₀ x*joint a g z.2.2 x ∂ν

/-- The failure part of the score. -/
def failure (a : V) (g : ℝ → ℝ) (z : ℝ × Bool × V) : ℝ := if z.2.1 = true then joint a g z.2.2 z.1 else 0

/-- The compensator part of the score. -/
def compensator (ν : Measure ℝ) (θ₀ : V) (l₀ : ℝ → ℝ) (a : V) (g : ℝ → ℝ) (z : ℝ × Bool × V) : ℝ := link θ₀ z.2.2*∫ x in Iic z.1, l₀ x*joint a g z.2.2 x ∂ν

/-- The integral of the squared size of a direction. -/
def squareMass (ν : Measure ℝ) (r : ℝ) (g f : ℝ → ℝ) : ℝ := ∫ x, f x*(r+|g x|)^2 ∂ν

/-- The bound for the second moment of the score. -/
def scoreVariance (ν : Measure ℝ) (θ₀ : V) (l₀ : ℝ → ℝ) (c : ℝ) (a : V) (g : ℝ → ℝ) : ℝ := 2*(Real.exp (‖θ₀‖*c)*squareMass ν (‖a‖*c) g l₀)+2*(Real.exp (‖θ₀‖*c)*mass ν (‖a‖*c) g l₀)^2

variable {P : Measure (ℝ × Bool × V)} {ν : Measure ℝ} {θ₀ a : V} {l₀ g : ℝ → ℝ} {B c W Q : ℝ}

omit [MeasurableSpace V] in
theorem coxScore_eq {n : ℕ} (d : Fin n → ℝ × Bool × V) : coxScore ν θ₀ l₀ d a g = normalized (term ν θ₀ l₀ a g) d := rfl

omit [MeasurableSpace V] in
/-- The compensator as a function of the time and the covariate. -/
theorem compensator_eq (hl₀ : Integrable l₀ ν) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (z : V) (y : ℝ) : ∫ x in Iic y, l₀ x*joint a g z x ∂ν = inner ℝ a z*(∫ x in Iic y, l₀ x ∂ν)+∫ x in Iic y, l₀ x*g x ∂ν := by
  rw [← integral_const_mul,← integral_add (hl₀.restrict.const_mul _) (integrable_mul hl₀ hg hB).restrict]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change l₀ x*(inner ℝ a z+g x) = inner ℝ a z*l₀ x+l₀ x*g x
  ring

variable [BorelSpace V]

theorem measurable_covariate (a : V) : Measurable fun z : V => (inner ℝ a z : ℝ) := (continuous_const.inner continuous_id).measurable

theorem measurable_link (θ : V) : Measurable (link θ) := Real.measurable_exp.comp (measurable_covariate θ)

theorem measurable_uncurry_joint (hg : Measurable g) (a : V) : Measurable (Function.uncurry (joint a g)) := ((measurable_covariate a).comp measurable_fst).add (hg.comp measurable_snd)

theorem measurable_term [SFinite ν] (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) : Measurable (term ν θ₀ l₀ a g) := by
  have m₁ {h : ℝ → ℝ} (hh : Measurable h) {B' : ℝ} (hB' : ∀ x, |h x| ≤ B') : Measurable fun y : ℝ => ∫ x in Iic y, l₀ x*h x ∂ν := by
    have h₁ : Measurable fun y : ℝ => HazardScore.term ν l₀ h (y,false) := (HazardScore.measurable_term hl₀ hh hB' hp₀).comp (measurable_id.prodMk measurable_const)
    have e : (fun y : ℝ => ∫ x in Iic y, l₀ x*h x ∂ν) = fun y => -HazardScore.term ν l₀ h (y,false) := by
      funext y
      simp [HazardScore.term]
    rw [e]
    exact h₁.neg
  have m₂ : Measurable fun y : ℝ => ∫ x in Iic y, l₀ x ∂ν := by
    have := m₁ (h := fun _ => 1) measurable_const (B' := 1) fun x => by simp
    simpa using this
  have m₃ := m₁ hg hB
  have mz : Measurable fun z : ℝ × Bool × V => z.2.2 := measurable_snd.comp measurable_snd
  have e : term ν θ₀ l₀ a g = fun z => (if z.2.1 = true then joint a g z.2.2 z.1 else 0)-link θ₀ z.2.2*(inner ℝ a z.2.2*(∫ x in Iic z.1, l₀ x ∂ν)+∫ x in Iic z.1, l₀ x*g x ∂ν) := by
    funext z
    rw [term,compensator_eq hl₀ hg hB]
  rw [e]
  refine Measurable.sub (Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true)) ((measurable_uncurry_joint hg a).comp (mz.prodMk measurable_fst)) measurable_const) ?_
  exact ((measurable_link θ₀).comp mz).mul ((((measurable_covariate a).comp mz).mul (m₂.comp measurable_fst)).add (m₃.comp measurable_fst))

omit [BorelSpace V] [MeasurableSpace V] in
theorem term_eq (z : ℝ × Bool × V) : term ν θ₀ l₀ a g z = failure a g z-compensator ν θ₀ l₀ a g z := rfl

theorem measurable_failure (hg : Measurable g) (a : V) : Measurable (failure a g) :=
  Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true)) ((measurable_uncurry_joint hg a).comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)) measurable_const

theorem measurable_compensator [SFinite ν] (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) : Measurable (compensator ν θ₀ l₀ a g) := by
  have e : compensator ν θ₀ l₀ a g = fun z => failure a g z-term ν θ₀ l₀ a g z := by
    funext z
    rw [term_eq,sub_sub_cancel]
  rw [e]
  exact (measurable_failure hg a).sub (measurable_term hl₀ hp₀ hg hB)

omit [BorelSpace V] [MeasurableSpace V] in
theorem abs_joint_le {z : V} (hz : ‖z‖ ≤ c) (x : ℝ) : |joint a g z x| ≤ ‖a‖*c+|g x| :=
  (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm a z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg a))) le_rfl)

omit [BorelSpace V] [MeasurableSpace V] in
theorem failure_le (hB : ∀ x, |g x| ≤ B) (hc : 0 ≤ c) {z : ℝ × Bool × V} (hz : ‖z.2.2‖ ≤ c) : |failure a g z| ≤ ‖a‖*c+B := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [failure]
  split_ifs
  · exact (abs_joint_le hz _).trans (add_le_add le_rfl (hB _))
  · rw [abs_zero]
    positivity

omit [BorelSpace V] [MeasurableSpace V] in
theorem compensator_le (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hc : 0 ≤ c) {z : ℝ × Bool × V} (hz : ‖z.2.2‖ ≤ c) : |compensator ν θ₀ l₀ a g z| ≤ Real.exp (‖θ₀‖*c)*mass ν (‖a‖*c) g l₀ := by
  have i := integrable_size hl₀ hg hB (‖a‖*c)
  have hs (x : ℝ) : 0 ≤ l₀ x*(‖a‖*c+|g x|) := mul_nonneg (hp₀ x) (add_nonneg (mul_nonneg (norm_nonneg a) hc) (abs_nonneg _))
  rw [compensator,abs_mul,abs_of_pos (link_pos _ _)]
  refine mul_le_mul (link_le hz θ₀) ?_ (abs_nonneg _) (Real.exp_nonneg _)
  refine (norm_integral_le_of_norm_le (f := fun x => l₀ x*joint a g z.2.2 x) i.restrict (ae_of_all _ fun x => ?_)).trans (setIntegral_le_integral i (ae_of_all _ hs))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp₀ x)]
  exact mul_le_mul_of_nonneg_left (abs_joint_le hz x) (hp₀ x)

variable [IsProbabilityMeasure P] [SFinite ν]

theorem integrable_failure (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hc : 0 ≤ c) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c) : Integrable (failure a g) P :=
  Integrable.of_bound (measurable_failure hg a).aestronglyMeasurable (‖a‖*c+B) (hz.mono fun _ h => failure_le hB hc h)

theorem integrable_compensator (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hc : 0 ≤ c) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c) : Integrable (compensator ν θ₀ l₀ a g) P :=
  Integrable.of_bound (measurable_compensator hl₀ hp₀ hg hB).aestronglyMeasurable _ (hz.mono fun _ h => compensator_le hl₀ hp₀ hg hB hc h)

omit [IsProbabilityMeasure P] in
/-- The two parts have the same mean for a nonnegative direction. -/
theorem integral_failure_eq_integral_compensator (hP : Compensated P ν θ₀ l₀)
    (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B)
      (hn : ∀ᵐ z ∂P, ∀ x, 0 ≤ joint a g z.2.2 x) :
    ∫ z, failure a g z ∂P = ∫ z, compensator ν θ₀ l₀ a g z ∂P := by
  have n₁ : ∀ᵐ z ∂P, 0 ≤ failure a g z := hn.mono fun z hz => by
    rw [failure]
    split_ifs
    · exact hz _
    · exact le_rfl
  have n₂ : ∀ᵐ z ∂P, 0 ≤ compensator ν θ₀ l₀ a g z := hn.mono fun z hz => mul_nonneg (link_pos _ _).le (integral_nonneg fun x => mul_nonneg (hp₀ x) (hz x))
  rw [integral_eq_lintegral_of_nonneg_ae n₁ (measurable_failure hg a).aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae n₂ (measurable_compensator hl₀ hp₀ hg hB).aestronglyMeasurable]
  congr 1
  have h := hP (fun z x => ENNReal.ofReal (joint a g z x)) (measurable_uncurry_joint hg a).ennreal_ofReal
  have e₁ : ∀ z : ℝ × Bool × V, ENNReal.ofReal (failure a g z) = if z.2.1 = true then ENNReal.ofReal (joint a g z.2.2 z.1) else 0 := fun z => by
    rw [failure]
    split_ifs
    · rfl
    · exact ENNReal.ofReal_zero
  simp only [e₁]
  rw [h]
  refine lintegral_congr_ae (hn.mono fun z hz => ?_)
  change ∫⁻ x in Iic z.1, ENNReal.ofReal (link θ₀ z.2.2*l₀ x)*ENNReal.ofReal (joint a g z.2.2 x) ∂ν = ENNReal.ofReal (compensator ν θ₀ l₀ a g z)
  have i : Integrable (fun x => l₀ x*joint a g z.2.2 x) ν :=
      integrable_mul hl₀ (measurable_joint hg a _) (CoxExpansion.abs_joint_le hB a _)
  rw [compensator,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (i.restrict.const_mul _) (ae_of_all _ fun x => mul_nonneg (link_pos _ _).le (mul_nonneg (hp₀ x) (hz x)))]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (link_pos _ _).le (hp₀ x)),mul_assoc]

/-- The score has mean zero. -/
theorem mean_term_eq_zero (hP : Compensated P ν θ₀ l₀) (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x)
    (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hc : 0 ≤ c) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c) : ∫ z,
      term ν θ₀ l₀ a g z ∂P = 0 := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let D : ℝ := ‖a‖*c+B
  have hD : 0 ≤ D := by positivity
  let g₁ : ℝ → ℝ := fun x => g x+D
  let g₂ : ℝ → ℝ := fun _ => D
  have m₁ : Measurable g₁ := hg.add_const D
  have m₂ : Measurable g₂ := measurable_const
  have b₁ (x : ℝ) : |g₁ x| ≤ B+D := (abs_add_le _ _).trans (add_le_add (hB x) (abs_of_nonneg hD).le)
  have b₂ (x : ℝ) : |g₂ x| ≤ D := (abs_of_nonneg hD).le
  have k₁ :=
      integral_failure_eq_integral_compensator (a := a) (g := g₁) hP hl₀ hp₀ m₁ b₁
        (hz.mono fun z h x => by
    have := (abs_le.mp ((abs_joint_le (a := a) (g := g) h x).trans (add_le_add le_rfl (hB x)))).1
    change 0 ≤ inner ℝ a z.2.2+(g x+D)
    change -D ≤ inner ℝ a z.2.2+g x at this
    linarith)
  have k₂ :=
      integral_failure_eq_integral_compensator (a := (0 : V)) (g := g₂) hP hl₀ hp₀ m₂ b₂
        (ae_of_all _ fun z x => by
    change 0 ≤ inner ℝ (0 : V) z.2.2+D
    rw [inner_zero_left,zero_add]
    exact hD)
  have i₁ := integrable_failure (P := P) (a := a) m₁ b₁ hc hz
  have i₂ := integrable_failure (P := P) (a := (0 : V)) m₂ b₂ hc hz
  have j₁ := integrable_compensator (P := P) (θ₀ := θ₀) (a := a) hl₀ hp₀ m₁ b₁ hc hz
  have j₂ := integrable_compensator (P := P) (θ₀ := θ₀) (a := (0 : V)) hl₀ hp₀ m₂ b₂ hc hz
  have e : ∀ z : ℝ × Bool × V, term ν θ₀ l₀ a g z = (failure a g₁ z-failure (0 : V) g₂ z)-(compensator ν θ₀ l₀ a g₁ z-compensator ν θ₀ l₀ (0 : V) g₂ z) := fun z => by
    rw [term_eq]
    congr 1
    · simp only [failure]
      split_ifs
      · change inner ℝ a z.2.2+g z.1 = inner ℝ a z.2.2+(g z.1+D)-(inner ℝ (0 : V) z.2.2+D)
        rw [inner_zero_left]
        ring
      · ring
    · rw [compensator,compensator,compensator,compensator_eq hl₀ hg hB,compensator_eq hl₀ m₁ b₁,compensator_eq hl₀ m₂ b₂,inner_zero_left]
      have h₁ : ∫ x in Iic z.1, l₀ x*g₁ x ∂ν = ∫ x in Iic z.1, l₀ x*g x ∂ν+∫ x in Iic z.1, l₀ x*g₂ x ∂ν := by
        rw [← integral_add (integrable_mul hl₀ hg hB).restrict (integrable_mul hl₀ m₂ b₂).restrict]
        exact integral_congr_ae (ae_of_all _ fun x => mul_add _ _ _)
      rw [h₁]
      ring
  simp only [e]
  have s₁ : Integrable (fun z => failure a g₁ z-failure (0 : V) g₂ z) P := i₁.sub i₂
  have s₂ : Integrable (fun z => compensator ν θ₀ l₀ a g₁ z-compensator ν θ₀ l₀ (0 : V) g₂ z) P := j₁.sub j₂
  rw [integral_sub s₁ s₂,integral_sub i₁ i₂,integral_sub j₁ j₂,k₁,k₂,sub_self]

omit [SFinite ν] in
/-- The second moment of the failure part. -/
theorem integral_sq_failure_le_exp (hP : Compensated P ν θ₀ l₀) (hl₀ : Integrable l₀ ν)
    (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hc : 0 ≤ c)
      (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c) :
    ∫ z, failure a g z^2 ∂P ≤ Real.exp (‖θ₀‖*c)*squareMass ν (‖a‖*c) g l₀ := by
  have ha : 0 ≤ ‖a‖*c := mul_nonneg (norm_nonneg a) hc
  have hs (x : ℝ) : 0 ≤ ‖a‖*c+|g x| := add_nonneg ha (abs_nonneg _)
  have i : Integrable (fun x => l₀ x*(‖a‖*c+|g x|)^2) ν := integrable_mul (B := (‖a‖*c+B)^2) hl₀ ((measurable_const.add (continuous_abs.measurable.comp hg)).pow_const 2) fun x => by
    rw [abs_pow,abs_of_nonneg (hs x)]
    exact pow_le_pow_left₀ (hs x) (add_le_add le_rfl (hB x)) 2
  have n : ∀ x, 0 ≤ l₀ x*(‖a‖*c+|g x|)^2 := fun x => mul_nonneg (hp₀ x) (sq_nonneg _)
  have hQ : 0 ≤ Real.exp (‖θ₀‖*c)*squareMass ν (‖a‖*c) g l₀ := mul_nonneg (Real.exp_nonneg _) (integral_nonneg n)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg _) ((measurable_failure hg a).pow_const 2).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hQ ?_
  have h := hP (fun z x => ENNReal.ofReal (joint a g z x^2)) ((measurable_uncurry_joint hg a).pow_const 2).ennreal_ofReal
  have e₁ : ∀ z : ℝ × Bool × V, ENNReal.ofReal (failure a g z^2) = if z.2.1 = true then ENNReal.ofReal (joint a g z.2.2 z.1^2) else 0 := fun z => by
    rw [failure]
    split_ifs
    · rfl
    · simp
  simp only [e₁]
  rw [h]
  have b : ∀ᵐ z ∂P, (∫⁻ x in Iic z.1, ENNReal.ofReal (link θ₀ z.2.2*l₀ x)*ENNReal.ofReal (joint a g z.2.2 x^2) ∂ν) ≤ ENNReal.ofReal (Real.exp (‖θ₀‖*c)*squareMass ν (‖a‖*c) g l₀) := hz.mono fun z h₁ => by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [squareMass,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (ae_of_all _ fun x => mul_nonneg (Real.exp_nonneg _) (n x))]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (link_pos _ _).le (hp₀ x)),mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (link_le h₁ θ₀) (mul_le_mul_of_nonneg_left ?_ (hp₀ x)) (mul_nonneg (hp₀ x) (sq_nonneg _)) (Real.exp_nonneg _))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_joint_le h₁ x) 2
  refine (lintegral_mono_ae b).trans ?_
  rw [lintegral_const,measure_univ,mul_one]

/-- The score of one observation is bounded and centered, with a bound for the second moment. -/
theorem centered_term (hP : Compensated P ν θ₀ l₀) (hl₀ : Integrable l₀ ν) (hp₀ : ∀ x, 0 ≤ l₀ x) (hg : Measurable g) (hB : ∀ x, |g x| ≤ B) (hc : 0 ≤ c) (hz : ∀ᵐ z ∂P, ‖z.2.2‖ ≤ c) :
    Centered P (term ν θ₀ l₀ a g) ((‖a‖*c+B)*(1+Real.exp (‖θ₀‖*c)*∫ x, l₀ x ∂ν)) (scoreVariance ν θ₀ l₀ c a g) := by
  refine ⟨measurable_term hl₀ hp₀ hg hB,hz.mono fun z h => ?_,
      mean_term_eq_zero hP hl₀ hp₀ hg hB hc hz,?_⟩
  · have h₁ := failure_le (a := a) hB hc h
    have h₂ := compensator_le (θ₀ := θ₀) (a := a) hl₀ hp₀ hg hB hc h
    have h₃ := mul_le_mul_of_nonneg_left (mass_le hl₀ hp₀ hg hB (‖a‖*c)) (Real.exp_nonneg (‖θ₀‖*c))
    have h₄ := abs_sub (failure a g z) (compensator ν θ₀ l₀ a g z)
    rw [term_eq]
    linarith
  · have k₁ := integral_sq_failure_le_exp (a := a) hP hl₀ hp₀ hg hB hc hz
    have f₁ : Integrable (fun z => failure a g z^2) P := Integrable.of_bound ((measurable_failure hg a).pow_const 2).aestronglyMeasurable ((‖a‖*c+B)^2) (hz.mono fun z h => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (failure_le hB hc h) 2)
    have f₂ : Integrable (fun z => 2*failure a g z^2+2*(Real.exp (‖θ₀‖*c)*mass ν (‖a‖*c) g l₀)^2) P := (f₁.const_mul 2).add (integrable_const _)
    have h₁ : ∀ᵐ z ∂P, term ν θ₀ l₀ a g z^2 ≤ 2*failure a g z^2+2*(Real.exp (‖θ₀‖*c)*mass ν (‖a‖*c) g l₀)^2 := hz.mono fun z h => by
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) (compensator_le (θ₀ := θ₀) (a := a) hl₀ hp₀ hg hB hc h) 2
      rw [sq_abs] at h₂
      rw [term_eq]
      nlinarith [sq_nonneg (failure a g z+compensator ν θ₀ l₀ a g z)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) f₂ h₁).trans ?_
    rw [integral_add (f₁.const_mul 2) (integrable_const _),integral_const_mul,integral_const,scoreVariance]
    simp only [probReal_univ,one_smul]
    linarith

end NonparametricBayes.CoxScore
end
