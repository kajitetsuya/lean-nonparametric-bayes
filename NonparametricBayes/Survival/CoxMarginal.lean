/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.TiltPosterior
public import NonparametricBayes.Survival.CoxFunctional
public import NonparametricBayes.Survival.CoxDirection
public import NonparametricBayes.Survival.HazardMarginal

/-! # Linear functionals in the Cox model, for data sequences
Ning and Castillo, arXiv:2205.12489v3, Section 3.2, pp. 11–13 of the PDF. A linear functional ⟨w,θ⟩+∫λb of the coefficient and the baseline hazard rate has a least favorable direction (a,g) with g = (b-M₁(a))/M₀, where the vector a solves an equation with the efficient information. The prior is changed in the direction (a,g'), where g' is the projection of g on the step functions. If the ratio of the integrals in condition (C1) tends to one, then the posterior law of the scaled and centered functional is asymptotically normal. This file is for sequences of data that satisfy the conditions in the limit.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes.CoxMarginal
open DyadicMean HaarBias HazardExpansion HazardLaplace HazardPath CoxExpansion CoxPairing CoxFunctional CoxDirection TiltPosterior

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The function part of the least favorable direction, with the value zero outside the unit interval. -/
def least (M : Moments V) (a : V) (b : ℝ → ℝ) : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (slope M a b)

/-- The error of the projection of the least favorable direction. -/
def missing (J : ℕ) (M : Moments V) (a : V) (b : ℝ → ℝ) (x : ℝ) : ℝ := projection J M a b x-least M a b x

/-- The functional of the differences of the parameters. -/
def functional (θ₀ : V) (l₀ : ℝ → ℝ) (w : V) (b : ℝ → ℝ) (θ : V) (l : ℝ → ℝ) : ℝ := inner ℝ w (θ-θ₀)+∫ x, (l x-l₀ x)*b x ∂unit

/-- The scaled functional with the efficient centering. -/
def scaled {n : ℕ} (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (w : V) (b : ℝ → ℝ) (a θ : V) (l : ℝ → ℝ) : ℝ := √(n : ℝ)*functional θ₀ l₀ w b θ l-coxScore unit θ₀ l₀ d a (least M a b)

/-- The log likelihood as a function on the parameter space of the prior. -/
def logLikelihood {Θ : Type*} {n : ℕ} (d : Fin n → ℝ × Bool × V) (th : Θ → V) (lam : Θ → ℝ → ℝ) (θ : Θ) : ℝ := coxLik unit d (th θ) (lam θ)

/-- The log likelihood at the changed parameters. -/
def movedLikelihood {Θ : Type*} {n : ℕ} (d : Fin n → ℝ × Bool × V) (th : Θ → V) (lam : Θ → ℝ → ℝ) (a : V) (g : ℝ → ℝ) (t : ℝ) (θ : Θ) : ℝ := coxLik unit d (th θ-(t/√(n : ℝ)) • a) (tilt (lam θ) g (t/√(n : ℝ)))

section fixed
variable {M : Moments V} {C m L B r : ℝ} {l₀ b : ℝ → ℝ} {a u w : V} {J : ℕ}

theorem least_apply {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : least M a b x = slope M a b x := indicator_of_mem hx _

theorem measurable_least (h : Smooth M C m L) (hb : Measurable b) : Measurable (least M a b) := (h.measurable_slope hb a).indicator measurableSet_Ioc

/-- The bound for the direction. -/
def size (C m B : ℝ) (a : V) : ℝ := (B+C*‖a‖)*m⁻¹

omit [InnerProductSpace ℝ V] in
theorem size_nonneg (hC : 0 ≤ C) (hm : 0 < m) (hB : 0 ≤ B) : 0 ≤ size C m B a := by
  unfold size
  positivity

theorem abs_slope_le_size (h : Smooth M C m L) (hB : ∀ x, |b x| ≤ B) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : |slope M a b x| ≤ size C m B a := by
  refine (h.slope_le hx).trans ?_
  have h₁ := hB x
  have h₂ := h.lower_pos
  unfold size
  gcongr

theorem abs_least_le_size (h : Smooth M C m L) (hB : ∀ x, |b x| ≤ B) (x : ℝ) : |least M a b x| ≤
    size C m B a := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [least_apply hx]
    exact abs_slope_le_size h hB hx
  · rw [least,indicator_of_notMem hx,abs_zero]
    exact size_nonneg h.bound_nonneg h.lower_pos ((abs_nonneg _).trans (hB 0))

theorem abs_projection_le_size (h : Smooth M C m L) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B)
    (x : ℝ) : |projection J M a b x| ≤ size C m B a := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [projection_apply hx]
    have k (y : ℝ) (hy : y ∈ cell J x) : |slope M a b y| ≤ size C m B a :=
        abs_slope_le_size h hB (cell_unit_le hx hy)
    refine abs_cellMean_le ?_ k
    exact Measure.integrableOn_of_bounded (M := size C m B a) (volume_cell_ne_top J x) (h.measurable_slope hb a).aestronglyMeasurable ((ae_restrict_iff' (measurableSet_cell J x)).mpr (ae_of_all _ k))
  · have : projection J M a b x = 0 := direction_zero hx
    rw [this,abs_zero]
    exact size_nonneg h.bound_nonneg h.lower_pos ((abs_nonneg _).trans (hB 0))

theorem missing_le (hr : 0 ≤ r) (h : ∀ x ∈ Ioc (0 : ℝ) 1, |projection J M a b x-slope M a b x| ≤ r) (x : ℝ) : |missing J M a b x| ≤ r := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [missing,least_apply hx]
    exact h x hx
  · have : projection J M a b x = 0 := direction_zero hx
    rw [missing,this,least,indicator_of_notMem hx,sub_zero,abs_zero]
    exact hr

/-- The functional is the LAN inner product with the least favorable direction. -/
theorem functional_eq (h : Smooth M C m L) {θ₀ θ : V} {l : ℝ → ℝ} (hl₀ : Integrable l₀ unit) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (ha : ∀ u, efficient l₀ M u a = inner ℝ w u-mixed l₀ M b u) :
    functional θ₀ l₀ w b θ l = pairing unit l₀ M (θ-θ₀) (fun x => l x-l₀ x) a (slope M a b) := by
  rw [h.pairing_eq hl₀ hb hB,ha,functional]
  ring

/-- The information of two directions that are uniformly close. -/
theorem abs_information_le (h : Smooth M C m L) (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x)
    {g g' : ℝ → ℝ} (hg : Measurable g) (hg' : Measurable g') {G E : ℝ}
      (hG : ∀ x ∈ Ioc (0 : ℝ) 1, |g x| ≤ G) (hG' : ∀ x ∈ Ioc (0 : ℝ) 1, |g' x| ≤ G)
        (hE : ∀ x ∈ Ioc (0 : ℝ) 1, |g x-g' x| ≤ E) :
    |information unit l₀ M a g-information unit l₀ M a g'| ≤ E*(2*(C*‖a‖)+2*G*C)*∫ x, l₀ x ∂unit := by
  have hC := h.bound_nonneg
  have hG₀ : 0 ≤ G := (abs_nonneg _).trans (hG 1 ⟨one_pos,le_rfl⟩)
  have hE₀ : 0 ≤ E := (abs_nonneg _).trans (hE 1 ⟨one_pos,le_rfl⟩)
  have k {f : ℝ → ℝ} (hf : Measurable f) (hF : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ G) : Integrable (fun x => l₀ x*(M.two a a x+2*(f x*M.one a x)+f x*(f x*M.zero x))) unit ∧ information unit l₀ M a f = ∫ x, l₀ x*(M.two a a x+2*(f x*M.one a x)+f x*(f x*M.zero x)) ∂unit := by
    have i₁ : Integrable (fun x => l₀ x*f x*(M.one a x+f x*M.zero x)) unit := by
      have := integrable_unit hl₀ (hf.mul ((h.one_measurable a).add (hf.mul h.zero_measurable))) (C := G*(C*‖a‖+G*C)) fun x hx => by
        change |f x*(M.one a x+f x*M.zero x)| ≤ _
        rw [abs_mul]
        refine mul_le_mul (hF x hx) ((abs_add_le _ _).trans (add_le_add (h.one_le a x) ?_)) (abs_nonneg _) hG₀
        rw [abs_mul]
        exact mul_le_mul (hF x hx) (h.zero_le x) (abs_nonneg _) hG₀
      refine this.congr (ae_of_all _ fun x => ?_)
      change l₀ x*(f x*(M.one a x+f x*M.zero x)) = _
      ring
    have i₂ : Integrable (fun x => l₀ x*(M.two a a x+f x*M.one a x)) unit := integrable_unit hl₀ ((h.two_measurable a a).add (hf.mul (h.one_measurable a))) (C := C*(‖a‖*‖a‖)+G*(C*‖a‖)) fun x hx => by
      refine (abs_add_le _ _).trans (add_le_add (h.two_le a a x) ?_)
      rw [abs_mul]
      exact mul_le_mul (hF x hx) (h.one_le a x) (abs_nonneg _) hG₀
    have e : (fun x => l₀ x*f x*(M.one a x+f x*M.zero x)+l₀ x*(M.two a a x+f x*M.one a x)) = fun x => l₀ x*(M.two a a x+2*(f x*M.one a x)+f x*(f x*M.zero x)) := by
      funext x
      ring
    refine ⟨e ▸ i₁.add i₂,?_⟩
    rw [← e,integral_add i₁ i₂]
    rfl
  obtain ⟨i,e⟩ := k hg hG
  obtain ⟨i',e'⟩ := k hg' hG'
  rw [e,e',← integral_sub i i',← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := fun x => l₀ x*(M.two a a x+2*(g x*M.one a x)+g x*(g x*M.zero x))-l₀ x*(M.two a a x+2*(g' x*M.one a x)+g' x*(g' x*M.zero x))) (hl₀.const_mul _) (ae_unit fun x hx => ?_)
  rw [show l₀ x*(M.two a a x+2*(g x*M.one a x)+g x*(g x*M.zero x))-l₀ x*(M.two a a x+2*(g' x*M.one a x)+g' x*(g' x*M.zero x)) = (g x-g' x)*(2*M.one a x+(g x+g' x)*M.zero x)*l₀ x by ring,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hp₀ x)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul (hE x hx) ?_ (abs_nonneg _) hE₀) (hp₀ x)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_two]
    exact mul_le_mul_of_nonneg_left (h.one_le a x) zero_le_two
  · rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) (h.zero_le x) (abs_nonneg _) (by positivity)
    linarith [hG x hx,hG' x hx]

/-- The information of the least favorable direction is the information of the slope. -/
theorem information_least_eq : information unit l₀ M a (least M a b) =
    information unit l₀ M a (slope M a b) := by
  rw [information,information,pairing,pairing]
  congr 1
  · exact integral_congr_ae (ae_unit fun x hx => by
      change l₀ x*least M a b x*(M.one a x+least M a b x*M.zero x) = _
      rw [least_apply hx])
  · exact integral_congr_ae (ae_unit fun x hx => by
      change l₀ x*(M.two a a x+least M a b x*M.one a x) = _
      rw [least_apply hx])

/-- The variance of the limit. -/
theorem information_eq_inner (h : Smooth M C m L) (hl₀ : Integrable l₀ unit) (hb : Measurable b)
    (hB : ∀ x, |b x| ≤ B) (ha : ∀ u, efficient l₀ M u a = inner ℝ w u-mixed l₀ M b u) :
    information unit l₀ M a (least M a b) = inner ℝ w a+∫ x, l₀ x*(slope M a b x*b x) ∂unit := by
  rw [information_least_eq,information,h.pairing_eq hl₀ hb hB,ha,sub_add_cancel,add_comm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change l₀ x*slope M a b x*b x = l₀ x*(slope M a b x*b x)
  ring

/-- The variance of the limit as a sum of two squared norms. -/
theorem information_eq (h : Smooth M C m L) (hl₀ : Integrable l₀ unit) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) (ha : ∀ u, efficient l₀ M u a = inner ℝ w u-mixed l₀ M b u) :
    information unit l₀ M a (least M a b) = efficient l₀ M a a+∫ x, l₀ x*(b x*(b x/M.zero x)) ∂unit := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have i₁ : Integrable (fun x => l₀ x*(b x*(M.one a x/M.zero x))) unit := integrable_unit hl₀ (hb.mul (h.measurable_quotient a)) (C := B*(C*‖a‖*m⁻¹)) fun x hx => by
    rw [abs_mul]
    exact mul_le_mul (hB x) (h.one_quotient_le a hx) (abs_nonneg _) hB₀
  have i₂ : Integrable (fun x => l₀ x*(slope M a b x*b x)) unit := integrable_unit hl₀ ((h.measurable_slope hb a).mul hb) (C := size C m B a*B) fun x hx => by
    rw [abs_mul]
    exact mul_le_mul (abs_slope_le_size h hB hx) (hB x) (abs_nonneg _)
        (size_nonneg h.bound_nonneg h.lower_pos hB₀)
  have e₁ := ha a
  rw [information_eq_inner h hl₀ hb hB ha,
      show inner ℝ w a = efficient l₀ M a a+mixed l₀ M b a by linarith,add_assoc]
  congr 1
  rw [mixed,← integral_add i₁ i₂]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change l₀ x*(b x*(M.one a x/M.zero x))+l₀ x*((b x-M.one a x)/M.zero x*b x) = l₀ x*(b x*(b x/M.zero x))
  ring

end fixed

section measurable
variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} {th : Θ → V} {lam : Θ → ℝ → ℝ}

omit [SecondCountableTopology V] in
theorem measurable_logLikelihood (ht : Measurable th) (hl : Measurable (Function.uncurry lam)) (d : Fin n → ℝ × Bool × V) : Measurable (logLikelihood d th lam) := by
  have hi (z : V) : Measurable fun θ => (inner ℝ (th θ) z : ℝ) := (continuous_id.inner continuous_const).measurable.comp ht
  change Measurable fun θ => ∑ i, ((if (d i).2.1 = true then inner ℝ (th θ) (d i).2.2+Real.log (lam θ (d i).1) else 0)-link (th θ) (d i).2.2*∫ x in Iic (d i).1, lam θ x ∂unit)
  refine Finset.measurable_fun_sum Finset.univ fun i _ => ?_
  have m₁ : Measurable fun θ => if (d i).2.1 then inner ℝ (th θ) (d i).2.2+Real.log (lam θ (d i).1) else (0 : ℝ) := by
    split_ifs
    · have h₁ : Measurable fun θ => (inner ℝ (th θ) (d i).2.2 : ℝ) := hi _
      have h₂ : Measurable fun θ => Real.log (lam θ (d i).1) := Real.measurable_log.comp (hl.comp (measurable_id.prodMk measurable_const))
      exact h₁.add h₂
    · exact measurable_const
  have m₂ : Measurable fun θ => link (th θ) (d i).2.2*∫ x in Iic (d i).1, lam θ x ∂unit := by
    refine (Real.measurable_exp.comp (hi _)).mul ?_
    have := HazardMarginal.measurable_integral (ν := unit) hl (f := fun _ => 1) measurable_const (Iic (d i).1)
    simpa using this
  exact m₁.sub m₂

omit [SecondCountableTopology V] in
theorem measurable_functional (ht : Measurable th) (hl : Measurable (Function.uncurry lam)) {l₀ b : ℝ → ℝ} (hl₀ : Measurable l₀) (hb : Measurable b) (θ₀ w : V) : Measurable fun θ => functional θ₀ l₀ w b (th θ) (lam θ) := by
  have h₁ : Measurable fun θ => (inner ℝ w (th θ-θ₀) : ℝ) := (continuous_const.inner (continuous_id.sub continuous_const)).measurable.comp ht
  have h₂ : Measurable (Function.uncurry fun (θ : Θ) x => lam θ x-l₀ x) := hl.sub (hl₀.comp measurable_snd)
  have h₃ := HazardMarginal.measurable_integral (ν := unit) h₂ hb univ
  simp only [Measure.restrict_univ] at h₃
  exact h₁.add h₃

omit [SecondCountableTopology V] in
theorem measurable_scaled (ht : Measurable th) (hl : Measurable (Function.uncurry lam)) {l₀ b : ℝ → ℝ} (hl₀ : Measurable l₀) (hb : Measurable b) (θ₀ : V) (M : Moments V) (d : Fin n → ℝ × Bool × V) (w a : V) : Measurable fun θ => scaled θ₀ l₀ M d w b a (th θ) (lam θ) :=
  ((measurable_functional ht hl hl₀ hb θ₀ w).const_mul _).sub measurable_const

end measurable

/-- The conditions on the prior laws, the sets of parameters close to the true one, and the rates. The sample size is n and the depth of the step functions is K n. The conditions on the rate ε follow from condition (P) of the paper. Positive information is a hypothesis here. -/
structure Scheme [MeasurableSpace V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (Pi : ∀ n, Measure (Θ n)) (th : ∀ n, Θ n → V) (lam : ∀ n, Θ n → ℝ → ℝ) (A : ∀ n, Set (Θ n)) (K : ℕ → ℕ) (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (C m L c κ : ℝ) (ε : ℕ → ℝ) : Prop where
  smooth : Smooth M C m L
  covariate_nonneg : 0 ≤ c
  measurable_true : Measurable l₀
  integrable_true : Integrable l₀ unit
  nonneg_true : ∀ x, 0 ≤ l₀ x
  information_pos : 0 < κ
  information : ∀ a, κ*‖a‖^2 ≤ efficient l₀ M a a
  prior_ne_zero : ∀ n, Pi n ≠ 0
  measurable_vector : ∀ n, Measurable (th n)
  measurable : ∀ n, Measurable (Function.uncurry (lam n))
  integrable : ∀ n θ, Integrable (lam n θ) unit
  pos : ∀ n θ x, 0 < lam n θ x
  measurable_close : ∀ n, MeasurableSet (A n)
  close_vector : ∀ n, ∀ θ ∈ A n, ‖th n θ-θ₀‖ ≤ ε n
  close : ∀ n, ∀ θ ∈ A n, ∫ x, |lam n θ x-l₀ x| ∂unit ≤ ε n
  rate_nonneg : ∀ n, 0 ≤ ε n
  rate : Tendsto ε atTop (𝓝 0)
  rate_square : Tendsto (fun n : ℕ => √(n : ℝ)*ε n^2) atTop (𝓝 0)
  rate_lower : ∀ᶠ n : ℕ in atTop, 1 ≤ √(n : ℝ)*ε n

/-- A linear functional with its least favorable direction. The projection error of the whole slope (b-M₁(a))/M₀ is small compared with the rate. Condition (B) of the paper is for b/M₀ only. -/
structure Admissible (K : ℕ → ℕ) (l₀ : ℝ → ℝ) (M : Moments V) (ε : ℕ → ℝ) (w : V) (b : ℝ → ℝ) (a : V) : Prop where
  measurable : Measurable b
  bounded : ∃ B, ∀ x, |b x| ≤ B
  equation : ∀ u, efficient l₀ M u a = inner ℝ w u-mixed l₀ M b u
  bias : ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ (∀ n, ∀ x ∈ Ioc (0 : ℝ) 1, |projection (K n) M a b x-slope M a b x| ≤ r n) ∧ Tendsto (fun n : ℕ => √(n : ℝ)*ε n*r n) atTop (𝓝 0)

/-- The properties of a sequence of data with the sample sizes N j. -/
structure Typical [MeasurableSpace V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] (Pi : ∀ n, Measure (Θ n)) (th : ∀ n, Θ n → V) (lam : ∀ n, Θ n → ℝ → ℝ) (A : ∀ n, Set (Θ n)) (θ₀ : V) (M : Moments V) (c δ : ℝ) (N : ℕ → ℕ) (d : ∀ j, Fin (N j) → ℝ × Bool × V) : Prop where
  size_pos : ∀ j, 0 < N j
  size : Tendsto N atTop atTop
  covariate : ∀ j i, ‖(d j i).2.2‖ ≤ c
  error_nonneg : 0 ≤ δ
  risk : ∀ j, Close θ₀ (d j) M δ
  finite : ∀ j, mass (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) univ ≠ ⊤
  close_mass : Tendsto (fun j => posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j))ᶜ) atTop (𝓝 0)

theorem mass_ne_zero {Θ : Type*} [MeasurableSpace Θ] {Pi : Measure Θ} (hPi : Pi ≠ 0) {f : Θ → ℝ} (hf : Measurable f) : mass Pi f univ ≠ 0 := by
  intro h
  have hm : Measurable fun x => ENNReal.ofReal (Real.exp (f x)) := (Real.measurable_exp.comp hf).ennreal_ofReal
  rw [TiltPosterior.mass,setLIntegral_univ,lintegral_eq_zero_iff hm] at h
  refine hPi (ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp ?_))
  filter_upwards [h] with θ hθ
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hθ

section
variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {th : ∀ n, Θ n → V} {lam : ∀ n, Θ n → ℝ → ℝ} {A : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {θ₀ : V} {l₀ : ℝ → ℝ} {M : Moments V} {C m L c κ : ℝ} {ε : ℕ → ℝ} {δ : ℝ} {N : ℕ → ℕ} {d : ∀ j, Fin (N j) → ℝ × Bool × V} {w a : V} {b : ℝ → ℝ}

omit [BorelSpace V] [SecondCountableTopology V] in
/-- The limits of the error terms. -/
theorem tendsto_abs_mul_linearError (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε)
    (hN : Tendsto N atTop atTop) (a : V) (B G I₀ t : ℝ) :
    Tendsto (fun j => abs t*linearError (N j) θ₀ c δ (ε (N j)) (G*ε (N j)) (G*I₀)+quadraticError (N j) θ₀ a c B δ (ε (N j)) I₀ t) atTop (𝓝 0) := by
  have e := h.rate.comp hN
  have s := h.rate_square.comp hN
  have r : Tendsto (fun j => (√(N j : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
  have x : Tendsto (fun j => Real.exp (abs t*(‖a‖*c+B)*(√(N j : ℝ))⁻¹)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp (r.const_mul (abs t*(‖a‖*c+B)))
    rw [mul_zero,Real.exp_zero] at this
    exact this
  have l₁ : Tendsto (fun j => abs t*(δ*(G+I₀*G)*ε (N j)+Real.exp (‖θ₀‖*c)*Real.exp c*(c*G+c^2*G*I₀)*(√(N j : ℝ)*ε (N j)^2))) atTop (𝓝 0) := by
    have := ((e.const_mul (δ*(G+I₀*G))).add (s.const_mul (Real.exp (‖θ₀‖*c)*Real.exp c*(c*G+c^2*G*I₀)))).const_mul (abs t)
    simpa using this
  have l₂ : Tendsto (fun j => linkBound θ₀ c*(abs t^3*(‖a‖*c+B)^3)*(I₀+1)*(Real.exp (abs t*(‖a‖*c+B)*(√(N j : ℝ))⁻¹)*(√(N j : ℝ))⁻¹)+t^2/2*((‖a‖*c+B)^2*(linkBound θ₀ c*((c+1)+(c^2+c)*I₀))*ε (N j)+δ*((‖a‖+B)^2*I₀)*(√(N j : ℝ))⁻¹)) atTop (𝓝 0) := by
    have := ((x.mul r).const_mul (linkBound θ₀ c*(abs t^3*(‖a‖*c+B)^3)*(I₀+1))).add (((e.const_mul ((‖a‖*c+B)^2*(linkBound θ₀ c*((c+1)+(c^2+c)*I₀)))).add (r.const_mul (δ*((‖a‖+B)^2*I₀)))).const_mul (t^2/2))
    simpa using this
  have l₃ := l₁.add l₂
  rw [add_zero] at l₃
  refine l₃.congr fun j => ?_
  rw [linearError,quadraticError]
  simp only [div_eq_mul_inv]
  ring

omit [SecondCountableTopology V] in
/-- The expansion of the likelihood in the least favorable direction. -/
theorem expansion (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hd : Typical Pi th lam A θ₀ M c δ N d) (hf : Admissible K l₀ M ε w b a)
    (hg : Tendsto (fun j => coxScore unit θ₀ l₀ (d j) a (projection (K (N j)) M a b)-coxScore unit θ₀ l₀ (d j) a (least M a b)) atTop (𝓝 0))
    (hr : ∀ q : ℚ, Tendsto (fun j => changeRatio (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) (A (N j)) (movedLikelihood (d j) (th (N j)) (lam (N j)) a (projection (K (N j)) M a b) q)) atTop (𝓝 1)) :
    Expansion (fun j => Pi (N j)) (fun j => logLikelihood (d j) (th (N j)) (lam (N j))) (fun j => A (N j)) (fun j θ => scaled θ₀ l₀ M (d j) w b a (th (N j) θ) (lam (N j) θ)) (fun q j => movedLikelihood (d j) (th (N j)) (lam (N j)) a (projection (K (N j)) M a b) q) (information unit l₀ M a (least M a b)) := by
  obtain ⟨B,hB⟩ := hf.bounded
  obtain ⟨r,hr₀,hr₁,hr₂⟩ := hf.bias
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hsm := h.smooth
  have hC := hsm.bound_nonneg
  have hl₀ := h.integrable_true
  have hp₀ := h.nonneg_true
  have hI₀ : 0 ≤ ∫ x, l₀ x ∂unit := integral_nonneg hp₀
  have hG₀ : 0 ≤ size C m B a := size_nonneg hC hsm.lower_pos hB₀
  let g (j : ℕ) : ℝ → ℝ := projection (K (N j)) M a b
  have mg (j : ℕ) : Measurable (g j) := measurable_projection
  have bg (j : ℕ) (x : ℝ) : |g j x| ≤ size C m B a := abs_projection_le_size hsm hf.measurable hB x
  have rN := hr₂.comp hd.size
  -- the error of the projection tends to zero
  have r₀ : Tendsto (fun j => r (N j)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun j => hr₀ _) ?_ rN
    filter_upwards [hd.size.eventually h.rate_lower] with j hj
    exact le_mul_of_one_le_left (hr₀ _) hj
  refine ⟨fun j => h.measurable_close _,fun j => measurable_logLikelihood (h.measurable_vector _) (h.measurable _) _,fun j => measurable_scaled (h.measurable_vector _) (h.measurable _) h.measurable_true hf.measurable _ _ _ _ _,fun j => mass_ne_zero (h.prior_ne_zero _) (measurable_logLikelihood (h.measurable_vector _) (h.measurable _) _),hd.finite,hd.close_mass,?_,fun q => ?_,hr⟩
  · -- the information is nonnegative
    have e := information_eq hsm hl₀ hf.measurable hB hf.equation
    rw [e]
    refine add_nonneg ((mul_nonneg h.information_pos.le (sq_nonneg _)).trans (h.information a)) (integral_nonneg_of_ae (ae_unit fun x hx => ?_))
    change 0 ≤ l₀ x*(b x*(b x/M.zero x))
    rw [← mul_div_assoc]
    exact mul_nonneg (hp₀ x) (div_nonneg (mul_self_nonneg _) (hsm.lower_pos.le.trans (hsm.lower x hx)))
  · -- the Gaussian form
    let D : ℝ := ‖a‖*(1+c)+size C m B a
    let I₀ : ℝ := ∫ x, l₀ x ∂unit
    let s (j : ℕ) : ℝ := coxScore unit θ₀ l₀ (d j) a (g j)-coxScore unit θ₀ l₀ (d j) a (least M a b)
    let e (j : ℕ) : ℝ := abs (q : ℝ)*abs (s j)+abs (q : ℝ)*(C*(1+I₀)*(√(N j : ℝ)*ε (N j)*r (N j)))+(abs (q : ℝ)*linearError (N j) θ₀ c δ (ε (N j)) (D*ε (N j)) (D*I₀)+quadraticError (N j) θ₀ a c (size C m B a) δ (ε (N j)) I₀ q)+(q : ℝ)^2/2*(r (N j)*(2*(C*‖a‖)+2*size C m B a*C)*I₀)
    have he : Tendsto e atTop (𝓝 0) := by
      have h₁ : Tendsto (fun j => abs (q : ℝ)*abs (s j)) atTop (𝓝 0) := by simpa using (hg.abs).const_mul (abs (q : ℝ))
      have h₂ : Tendsto (fun j => abs (q : ℝ)*(C*(1+I₀)*(√(N j : ℝ)*ε (N j)*r (N j)))) atTop (𝓝 0) := by simpa using (rN.const_mul (C*(1+I₀))).const_mul (abs (q : ℝ))
      have h₃ := tendsto_abs_mul_linearError (δ := δ) h hd.size a (size C m B a) D I₀ q
      have h₄ : Tendsto (fun j => (q : ℝ)^2/2*(r (N j)*(2*(C*‖a‖)+2*size C m B a*C)*I₀)) atTop (𝓝 0) := by simpa using ((r₀.mul_const (2*(C*‖a‖)+2*size C m B a*C)).mul_const I₀).const_mul ((q : ℝ)^2/2)
      simpa using ((h₁.add h₂).add h₃).add h₄
    refine ⟨e,he,?_⟩
    filter_upwards [(h.rate.comp hd.size).eventually (ge_mem_nhds one_pos)] with j hj θ hθ
    have hε : ε (N j) ≤ 1 := hj
    have hε₀ := h.rate_nonneg (N j)
    have hn := hd.size_pos j
    have hv := h.close_vector _ θ hθ
    have h₁ := h.close _ θ hθ
    have hl := h.integrable (N j) θ
    have hk : Integrable (fun x => lam (N j) θ x-l₀ x) unit := hl.sub hl₀
    have hc := h.covariate_nonneg
    have hκ : |functional θ₀ l₀ w b (th (N j) θ) (lam (N j) θ)-pairing unit l₀ M (th (N j) θ-θ₀) (fun x => lam (N j) θ x-l₀ x) a (g j)| ≤ r (N j)*C*(ε (N j)+ε (N j)*I₀) := by
      rw [functional_eq hsm hl₀ hf.measurable hB hf.equation]
      refine (hsm.abs_pairing_le hk hl₀ hp₀ (hsm.measurable_slope hf.measurable a) (mg j)
          (G := size C m B a) (fun x hx => abs_slope_le_size hsm hB hx) (fun x _ => bg j x) fun x hx
            => (abs_sub_comm _ _).trans_le (hr₁ _ x hx)).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_right hv hI₀)) (mul_nonneg (hr₀ _) hC)
    have k :=
        abs_centered_le hn hc (hd.covariate j) hsm.toBounded (hd.risk j) hd.error_nonneg hl
          (h.pos _ θ) hl₀ hp₀ (mg j) (bg j) hv hε h₁ hκ q
    have ha₀ : 0 ≤ ‖a‖*(1+c) := by positivity
    have m₁ : mass unit (‖a‖*(1+c)) (g j) (fun x => |lam (N j) θ x-l₀ x|) ≤ D*ε (N j) := (mass_le hk.abs (fun _ => abs_nonneg _) (mg j) (bg j) _).trans (mul_le_mul_of_nonneg_left h₁ (add_nonneg ha₀ hG₀))
    have m₀ : mass unit (‖a‖*(1+c)) (g j) l₀ ≤ D*I₀ := mass_le hl₀ hp₀ (mg j) (bg j) _
    have l₁ : linearError (N j) θ₀ c δ (ε (N j)) (mass unit (‖a‖*(1+c)) (g j) fun x => |lam (N j) θ x-l₀ x|) (mass unit (‖a‖*(1+c)) (g j) l₀) ≤ linearError (N j) θ₀ c δ (ε (N j)) (D*ε (N j)) (D*I₀) := by
      have := hd.error_nonneg
      unfold linearError
      gcongr
    have k₂ :=
        abs_information_le (a := a) hsm hl₀ hp₀ (mg j) (measurable_least hsm hf.measurable)
          (fun x _ => bg j x) (fun x _ => abs_least_le_size hsm hB x) (E := r (N j)) fun x hx => by
      rw [least_apply hx]
      exact hr₁ _ x hx
    have e₁ : (q : ℝ)*scaled θ₀ l₀ M (d j) w b a (th (N j) θ) (lam (N j) θ)+logLikelihood (d j) (th (N j)) (lam (N j)) θ-movedLikelihood (d j) (th (N j)) (lam (N j)) a (g j) q θ-(q : ℝ)^2/2*information unit l₀ M a (least M a b) =
        (q : ℝ)*s j+(((q : ℝ)*centered unit θ₀ l₀ (d j) a (g j) (functional θ₀ l₀ w b (th (N j) θ) (lam (N j) θ))+coxLik unit (d j) (th (N j) θ) (lam (N j) θ)-coxLik unit (d j) (th (N j) θ-((q : ℝ)/√(N j : ℝ)) • a) (tilt (lam (N j) θ) (g j) ((q : ℝ)/√(N j : ℝ)))-(q : ℝ)^2/2*information unit l₀ M a (g j))+(q : ℝ)^2/2*(information unit l₀ M a (g j)-information unit l₀ M a (least M a b))) := by
      rw [scaled,centered,logLikelihood,movedLikelihood]
      ring
    change |(q : ℝ)*scaled θ₀ l₀ M (d j) w b a (th (N j) θ) (lam (N j) θ)+logLikelihood (d j) (th (N j)) (lam (N j)) θ-movedLikelihood (d j) (th (N j)) (lam (N j)) a (g j) q θ-(q : ℝ)^2/2*information unit l₀ M a (least M a b)| ≤ e j
    rw [e₁]
    have k₃ := mul_le_mul_of_nonneg_left k₂ (by positivity : 0 ≤ (q : ℝ)^2/2)
    have k₄ : |(q : ℝ)^2/2*(information unit l₀ M a (g j)-information unit l₀ M a (least M a b))| = (q : ℝ)^2/2*|information unit l₀ M a (g j)-information unit l₀ M a (least M a b)| := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)^2/2)]
    have l₂ := mul_le_mul_of_nonneg_left l₁ (abs_nonneg (q : ℝ))
    refine (abs_add_le _ _).trans ((add_le_add (abs_mul _ _).le (abs_add_le _ _)).trans ?_)
    rw [k₄]
    change _ ≤ abs (q : ℝ)*abs (s j)+abs (q : ℝ)*(C*(1+I₀)*(√(N j : ℝ)*ε (N j)*r (N j)))+(abs (q : ℝ)*linearError (N j) θ₀ c δ (ε (N j)) (D*ε (N j)) (D*I₀)+quadraticError (N j) θ₀ a c (size C m B a) δ (ε (N j)) I₀ q)+(q : ℝ)^2/2*(r (N j)*(2*(C*‖a‖)+2*size C m B a*C)*I₀)
    linarith

end
end NonparametricBayes.CoxMarginal
end
