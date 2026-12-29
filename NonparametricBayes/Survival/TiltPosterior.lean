/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardLaplace
public import NonparametricBayes.Survival.LaplaceRational
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Posterior laws, changes of the likelihood, and normal limits
A posterior law is given by a prior law and by any real log likelihood. If a random variable X, a change L' of the log likelihood L, and a constant V satisfy tX+L = L'+t²V/2 up to a small error on a set of large posterior mass, and if the integrals of the likelihoods exp(L') and exp(L) are asymptotically equal, then the posterior law of X is asymptotically normal with variance V. This is the argument for the semiparametric Bernstein–von Mises theorem in Ning and Castillo, arXiv:2205.12489v3, Theorem 1, p. 12 of the PDF. The likelihood here is arbitrary.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.TiltPosterior
open HazardLaplace FractionalPosterior

variable {Θ : Type*} [MeasurableSpace Θ]

/-- The integral of the likelihood over a set. -/
def mass (Pi : Measure Θ) (L : Θ → ℝ) (A : Set Θ) : ℝ≥0∞ := ∫⁻ θ in A, ENNReal.ofReal (Real.exp (L θ)) ∂Pi

/-- The posterior law on a set of parameters. -/
def restricted (Pi : Measure Θ) (L : Θ → ℝ) (A : Set Θ) : Measure Θ := (mass Pi L A)⁻¹ • (Pi.restrict A).withDensity fun θ => ENNReal.ofReal (Real.exp (L θ))

/-- The posterior law. -/
def posterior (Pi : Measure Θ) (L : Θ → ℝ) : Measure Θ := restricted Pi L univ

/-- The ratio of the integrals of a changed likelihood over A and of the likelihood over the whole space. -/
def changeRatio (Pi : Measure Θ) (L : Θ → ℝ) (A : Set Θ) (L' : Θ → ℝ) : ℝ≥0∞ := (mass Pi L univ)⁻¹*mass Pi L' A

variable {Pi : Measure Θ} {L L' X : Θ → ℝ} {A E : Set Θ}

theorem restricted_apply (hE : MeasurableSet E) : restricted Pi L A E = (mass Pi L A)⁻¹*mass Pi L (E ∩ A) := by
  rw [restricted,smul_apply,withDensity_apply _ hE,Measure.restrict_restrict hE,smul_eq_mul]
  rfl

theorem posterior_apply (hE : MeasurableSet E) : posterior Pi L E = (mass Pi L univ)⁻¹*mass Pi L E := by
  rw [posterior,restricted_apply hE,inter_univ]

theorem restricted_le : restricted Pi L A univ ≤ 1 := by
  rw [restricted_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.inv_mul_le_one _

theorem mass_mono {A' : Set Θ} (h : A' ⊆ A) : mass Pi L A' ≤ mass Pi L A := lintegral_mono_set h

theorem isProbabilityMeasure_posterior (h₀ : mass Pi L univ ≠ 0) (h₁ : mass Pi L univ ≠ ⊤) :
    IsProbabilityMeasure (posterior Pi L) :=
  ⟨by rw [posterior_apply MeasurableSet.univ,ENNReal.inv_mul_cancel h₀ h₁]⟩

theorem isProbabilityMeasure_restricted (hA : MeasurableSet A) (h₁ : mass Pi L univ ≠ ⊤)
    (hm : posterior Pi L A ≠ 0) : IsProbabilityMeasure (restricted Pi L A) := by
  rw [posterior_apply hA] at hm
  refine ⟨?_⟩
  rw [restricted_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.inv_mul_cancel (right_ne_zero_of_mul hm) (ne_top_of_le_ne_top h₁ (mass_mono (subset_univ A)))

/-- The reciprocal of the integral over A. -/
theorem inv_mass (hA : MeasurableSet A) (h₀ : mass Pi L univ ≠ 0) (h₁ : mass Pi L univ ≠ ⊤) : (mass Pi L A)⁻¹ = (posterior Pi L A)⁻¹*(mass Pi L univ)⁻¹ := by
  rw [posterior_apply hA,ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr h₁)) (Or.inl (ENNReal.inv_ne_top.mpr h₀)),inv_inv,mul_right_comm,ENNReal.mul_inv_cancel h₀ h₁,one_mul]

/-- The integral of a function under the posterior law on A. -/
theorem lintegral_restricted (hL : Measurable L) {g : Θ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ θ, g θ ∂restricted Pi L A = (mass Pi L A)⁻¹*∫⁻ θ in A, g θ*ENNReal.ofReal (Real.exp (L θ)) ∂Pi := by
  have h₁ : Measurable fun θ => ENNReal.ofReal (Real.exp (L θ)) := (Real.measurable_exp.comp hL).ennreal_ofReal
  rw [restricted,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ h₁ hg,smul_eq_mul]
  simp only [_root_.Pi.mul_apply,mul_comm]

/-- The posterior mass of a set is at most its mass under the law on A plus the mass outside A. -/
theorem posterior_le (hA : MeasurableSet A) (hE : MeasurableSet E) : posterior Pi L E ≤ restricted Pi L A E+posterior Pi L Aᶜ := by
  refine (measure_mono (t := (E ∩ A) ∪ Aᶜ) fun θ hθ => ?_).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  · by_cases h : θ ∈ A
    · exact Or.inl ⟨hθ,h⟩
    · exact Or.inr h
  · rw [posterior_apply (hE.inter hA),restricted_apply hE]
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr (mass_mono (subset_univ A))) le_rfl

/-- Integrals of bounded functions under the posterior law and under the law on A. -/
theorem integral_close_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hA : MeasurableSet A) (h₀ : mass Pi L univ ≠ 0) (h₁ : mass Pi L univ ≠ ⊤)
      (hm : posterior Pi L A ≠ 0) {f : Θ → F} (hf : AEStronglyMeasurable f (posterior Pi L))
        (hb : ∀ θ, ‖f θ‖ ≤ 1) :
    ‖∫ θ, f θ ∂posterior Pi L-∫ θ, f θ ∂restricted Pi L A‖ ≤ 2*(posterior Pi L).real Aᶜ := by
  have hp := isProbabilityMeasure_posterior h₀ h₁
  let P := posterior Pi L
  have e : restricted Pi L A = (P A)⁻¹ • P.restrict A := by
    refine Measure.ext fun E hE => ?_
    rw [smul_apply,Measure.restrict_apply hE,smul_eq_mul,restricted_apply hE,inv_mass hA h₀ h₁,posterior_apply (hE.inter hA),mul_assoc]
  have i : Integrable f P := Integrable.of_bound hf 1 (ae_of_all _ hb)
  have r₀ : 0 < P.real A := ENNReal.toReal_pos hm (measure_ne_top _ _)
  have r₁ : P.real Aᶜ = 1-P.real A := probReal_compl_eq_one_sub hA
  have b₁ : ‖∫ θ in A, f θ ∂P‖ ≤ P.real A := by
    have := norm_setIntegral_le_of_norm_le_const (μ := P) (s := A) (f := f) (C := 1) (measure_lt_top _ _) fun θ _ => hb θ
    simpa using this
  have b₂ : ‖∫ θ in Aᶜ, f θ ∂P‖ ≤ P.real Aᶜ := by
    have := norm_setIntegral_le_of_norm_le_const (μ := P) (s := Aᶜ) (f := f) (C := 1) (measure_lt_top _ _) fun θ _ => hb θ
    simpa using this
  have e₁ : ∫ θ, f θ ∂P-∫ θ, f θ ∂restricted Pi L A = ∫ θ in Aᶜ, f θ ∂P-((P.real A)⁻¹-1) • ∫ θ in A, f θ ∂P := by
    rw [e,integral_smul_measure,← integral_add_compl hA i,ENNReal.toReal_inv,sub_smul,one_smul]
    change _-(P.real A)⁻¹ • _ = _
    abel
  change ‖∫ θ, f θ ∂P-_‖ ≤ _
  rw [e₁]
  refine (norm_sub_le _ _).trans ?_
  have r₂ : 0 ≤ (P.real A)⁻¹-1 := by
    have : 1 ≤ (P.real A)⁻¹ := (one_le_inv₀ r₀).mpr measureReal_le_one
    linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r₂]
  have b₃ := mul_le_mul_of_nonneg_left b₁ r₂
  have e₂ : ((P.real A)⁻¹-1)*P.real A = P.real Aᶜ := by
    rw [r₁,sub_mul,inv_mul_cancel₀ r₀.ne',one_mul]
  change _ ≤ 2*P.real Aᶜ
  linarith

/-- The ratio normalized on A. -/
theorem ratio_eq (hA : MeasurableSet A) (h₀ : mass Pi L univ ≠ 0) (h₁ : mass Pi L univ ≠ ⊤) : (mass Pi L A)⁻¹*mass Pi L' A = (posterior Pi L A)⁻¹*changeRatio Pi L A L' := by
  rw [inv_mass hA h₀ h₁,mul_assoc,changeRatio]

/-- An upper bound for the exponential moments of X under the posterior law on A. -/
theorem exponential_le (hA : MeasurableSet A) (hL : Measurable L) (hX : Measurable X) {t b : ℝ} (h : ∀ θ ∈ A, t*X θ+L θ ≤ L' θ+b) :
    ∫⁻ θ, ENNReal.ofReal (Real.exp (t*X θ)) ∂restricted Pi L A ≤ ENNReal.ofReal (Real.exp b)*((mass Pi L A)⁻¹*mass Pi L' A) := by
  rw [lintegral_restricted hL (g := fun θ => ENNReal.ofReal (Real.exp (t*X θ))) (Real.measurable_exp.comp (hX.const_mul t)).ennreal_ofReal,mul_left_comm]
  exact mul_le_mul' le_rfl (laplace_le (Pi := Pi) hA (f := fun θ => t*X θ) (g := L) (g' := L') h)

/-- A lower bound for the exponential moments of X under the posterior law on A. -/
theorem le_exponential (hA : MeasurableSet A) (hL : Measurable L) (hX : Measurable X) {t b : ℝ} (h : ∀ θ ∈ A, L' θ+b ≤ t*X θ+L θ) :
    ENNReal.ofReal (Real.exp b)*((mass Pi L A)⁻¹*mass Pi L' A) ≤ ∫⁻ θ, ENNReal.ofReal (Real.exp (t*X θ)) ∂restricted Pi L A := by
  rw [lintegral_restricted hL (g := fun θ => ENNReal.ofReal (Real.exp (t*X θ))) (Real.measurable_exp.comp (hX.const_mul t)).ennreal_ofReal,mul_left_comm]
  exact mul_le_mul' le_rfl (le_laplace (Pi := Pi) hA (f := fun θ => t*X θ) (g := L) (g' := L') h)

/-- Sequences of priors, likelihoods, sets, and random variables with the Gaussian form of the change of the likelihood. The conditions are needed only for rational arguments. -/
structure Expansion {Θ : ℕ → Type*} [∀ j, MeasurableSpace (Θ j)] (Pi : ∀ j, Measure (Θ j)) (L : ∀ j, Θ j → ℝ) (A : ∀ j, Set (Θ j)) (X : ∀ j, Θ j → ℝ) (L' : ℚ → ∀ j, Θ j → ℝ) (V : ℝ) : Prop where
  measurableSet : ∀ j, MeasurableSet (A j)
  measurable_log : ∀ j, Measurable (L j)
  measurable : ∀ j, Measurable (X j)
  mass_pos : ∀ j, mass (Pi j) (L j) univ ≠ 0
  mass_finite : ∀ j, mass (Pi j) (L j) univ ≠ ⊤
  outside : Tendsto (fun j => posterior (Pi j) (L j) (A j)ᶜ) atTop (𝓝 0)
  variance_nonneg : 0 ≤ V
  form : ∀ q : ℚ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ θ ∈ A j, |q*X j θ+L j θ-L' q j θ-(q : ℝ)^2/2*V| ≤ e j
  ratio : ∀ q : ℚ, Tendsto (fun j => changeRatio (Pi j) (L j) (A j) (L' q j)) atTop (𝓝 1)

namespace Expansion
variable {Θ : ℕ → Type*} [∀ j, MeasurableSpace (Θ j)] {Pi : ∀ j, Measure (Θ j)} {L : ∀ j, Θ j → ℝ} {A : ∀ j, Set (Θ j)} {X : ∀ j, Θ j → ℝ} {L' : ℚ → ∀ j, Θ j → ℝ} {V : ℝ} (h : Expansion Pi L A X L' V)
include h

theorem tendsto_inside : Tendsto (fun j => posterior (Pi j) (L j) (A j)) atTop (𝓝 1) := by
  have hpr (j : ℕ) := isProbabilityMeasure_posterior (h.mass_pos j) (h.mass_finite j)
  have h₂ : Tendsto (fun j => 1-posterior (Pi j) (L j) (A j)ᶜ) atTop (𝓝 (1-0)) := ENNReal.Tendsto.sub tendsto_const_nhds h.outside (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h₂
  refine h₂.congr fun j => ?_
  rw [← prob_compl_eq_one_sub (h.measurableSet j).compl,compl_compl]

/-- The Laplace transforms converge at rational arguments. -/
theorem tendsto_lintegral_restricted (q : ℚ) :
    Tendsto (fun j => ∫⁻ θ, ENNReal.ofReal (Real.exp (q*X j θ)) ∂restricted (Pi j) (L j) (A j))
      atTop (𝓝 (ENNReal.ofReal (Real.exp ((q : ℝ)^2/2*V)))) := by
  obtain ⟨e,he,hb⟩ := h.form q
  have hS : Tendsto (fun j => (mass (Pi j) (L j) (A j))⁻¹*mass (Pi j) (L' q j) (A j)) atTop (𝓝 1) := by
    have h₂ :=
        ENNReal.Tendsto.mul h.tendsto_inside.inv (Or.inr ENNReal.one_ne_top) (h.ratio q)
          (Or.inl one_ne_zero)
    rw [inv_one,mul_one] at h₂
    exact h₂.congr fun j => (ratio_eq (h.measurableSet j) (h.mass_pos j) (h.mass_finite j)).symm
  have lim {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 ((q : ℝ)^2/2*V))) : Tendsto (fun j => ENNReal.ofReal (Real.exp (s j))*((mass (Pi j) (L j) (A j))⁻¹*mass (Pi j) (L' q j) (A j))) atTop (𝓝 (ENNReal.ofReal (Real.exp ((q : ℝ)^2/2*V)))) := by
    have h₃ : Tendsto (fun j => ENNReal.ofReal (Real.exp (s j))) atTop (𝓝 (ENNReal.ofReal (Real.exp ((q : ℝ)^2/2*V)))) := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hs)
    have h₄ := ENNReal.Tendsto.mul h₃ (Or.inr ENNReal.one_ne_top) hS (Or.inl one_ne_zero)
    rwa [mul_one] at h₄
  have l₁ := lim (s := fun j => (q : ℝ)^2/2*V-e j) (by simpa using (tendsto_const_nhds (x := (q : ℝ)^2/2*V)).sub he)
  have l₂ := lim (s := fun j => (q : ℝ)^2/2*V+e j) (by simpa using (tendsto_const_nhds (x := (q : ℝ)^2/2*V)).add he)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l₁ l₂ (hb.mono fun j hj => ?_) (hb.mono fun j hj => ?_)
  · exact le_exponential (h.measurableSet j) (h.measurable_log j) (h.measurable j) fun θ hθ => by linarith [(abs_le.mp (hj θ hθ)).1]
  · exact exponential_le (h.measurableSet j) (h.measurable_log j) (h.measurable j) fun θ hθ => by linarith [(abs_le.mp (hj θ hθ)).2]

/-- The normal limit, for the characteristic function at one of the posterior law on A. -/
theorem tendsto_integral_restricted :
    Tendsto (fun j => ∫ θ, Complex.exp ((X j θ : ℂ)*Complex.I) ∂restricted (Pi j) (L j) (A j)) atTop
      (𝓝 ((Real.exp (-(V/2)) : ℝ) : ℂ)) := by
  let v : NNReal := ⟨V,h.variance_nonneg⟩
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (h.tendsto_inside.eventually (lt_mem_nhds zero_lt_one))
  have hq (j : ℕ) : IsProbabilityMeasure (restricted (Pi (j+j₀)) (L (j+j₀)) (A (j+j₀))) :=
      isProbabilityMeasure_restricted (h.measurableSet _) (h.mass_finite _)
        (hj₀ _ (Nat.le_add_left _ _)).ne'
  let P (j : ℕ) : ProbabilityMeasure ℝ := ⟨(restricted (Pi (j+j₀)) (L (j+j₀)) (A (j+j₀))).map (X (j+j₀)),(Measure.isProbabilityMeasure_map_iff (h.measurable _).aemeasurable).mpr (hq j)⟩
  have W : Tendsto P atTop (𝓝 (centered v)) := by
    refine LaplaceRational.tendsto_weak_of_rational
        (fun t => by rw [gaussian_transform_eq]; exact ENNReal.ofReal_ne_top) fun q => ?_
    rw [gaussian_transform_eq]
    have e : (v : ℝ)*(q : ℝ)^2/2 = (q : ℝ)^2/2*V := by
      change V*(q : ℝ)^2/2 = _
      ring
    rw [e]
    refine ((tendsto_add_atTop_iff_nat j₀).mpr (h.tendsto_lintegral_restricted q)).congr fun j => ?_
    exact (lintegral_map (expo_measurable (q : ℝ)) (h.measurable (j+j₀))).symm
  have F := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp W) 1
  refine (tendsto_add_atTop_iff_nat j₀).mp ?_
  have e₁ : charFun ((centered v : ProbabilityMeasure ℝ) : Measure ℝ) 1 = ((Real.exp (-(V/2)) : ℝ) : ℂ) := by
    change charFun (ProbabilityTheory.gaussianReal 0 v) 1 = _
    rw [ProbabilityTheory.charFun_gaussianReal]
    push_cast
    congr 1
    change (1 : ℂ)*0*Complex.I-((V : ℝ) : ℂ)*1^2/2 = _
    ring
  rw [e₁] at F
  refine F.congr fun j => ?_
  rw [charFun_apply_real]
  change ∫ x, _ ∂((restricted (Pi (j+j₀)) (L (j+j₀)) (A (j+j₀))).map _) = _
  rw [integral_map (h.measurable _).aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp

/-- The normal limit, for the characteristic function at one of the posterior law. -/
theorem tendsto_normal :
    Tendsto (fun j => ∫ θ, Complex.exp ((X j θ : ℂ)*Complex.I) ∂posterior (Pi j) (L j)) atTop
      (𝓝 ((Real.exp (-(V/2)) : ℝ) : ℂ)) := by
  have hpr (j : ℕ) := isProbabilityMeasure_posterior (h.mass_pos j) (h.mass_finite j)
  have r : Tendsto (fun j => 2*(posterior (Pi j) (L j)).real (A j)ᶜ) atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.outside).const_mul 2
    rw [ENNReal.toReal_zero,mul_zero] at this
    exact this
  have d : Tendsto (fun j => ∫ θ, Complex.exp ((X j θ : ℂ)*Complex.I) ∂posterior (Pi j) (L j)-∫ θ, Complex.exp ((X j θ : ℂ)*Complex.I) ∂restricted (Pi j) (L j) (A j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
        ((h.tendsto_inside.eventually (lt_mem_nhds zero_lt_one)).mono fun j hj => ?_) r
    refine integral_close_le (h.measurableSet j) (h.mass_pos j) (h.mass_finite j) hj.ne' ?_ fun θ =>
        (Complex.norm_exp_ofReal_mul_I _).le
    exact (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (h.measurable j)).mul_const _)).aestronglyMeasurable
  have := d.add h.tendsto_integral_restricted
  simpa using this

/-- The random variables are bounded in probability under the posterior laws. -/
theorem exists_bounded {η : ℝ} (hη : 0 < η) : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ j in atTop,
    posterior (Pi j) (L j) {θ | R < |X j θ|} ≤ ENNReal.ofReal η := by
  let S : ℝ := Real.exp (V/2)+1
  have hS : 0 < S := by positivity
  let R : ℝ := max 0 (Real.log (4*S/η))
  have b (q : ℚ) (hq : (q : ℝ)^2 = 1) : ∀ᶠ j in atTop, ∫⁻ θ, ENNReal.ofReal (Real.exp (q*X j θ)) ∂restricted (Pi j) (L j) (A j) ≤ ENNReal.ofReal S := by
    have h₁ := h.tendsto_lintegral_restricted q
    rw [show (q : ℝ)^2/2*V = V/2 by rw [hq]; ring] at h₁
    exact h₁.eventually (ge_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff hS).mpr (lt_add_one _)))
  refine ⟨R,le_max_left _ _,?_⟩
  filter_upwards [b 1 (by norm_num),b (-1) (by norm_num),h.outside.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η/2)))] with j h₁ h₂ h₃
  have mX := h.measurable j
  have hm : MeasurableSet {θ | R < |X j θ|} := measurableSet_lt measurable_const (continuous_abs.measurable.comp mX)
  have m (q : ℚ) : Measurable fun θ => ENNReal.ofReal (Real.exp (q*X j θ)) := (Real.measurable_exp.comp (mX.const_mul _)).ennreal_ofReal
  have hp : 0 < Real.exp R := Real.exp_pos R
  have k (q : ℚ) (hq : ∫⁻ θ, ENNReal.ofReal (Real.exp (q*X j θ)) ∂restricted (Pi j) (L j) (A j) ≤ ENNReal.ofReal S) : restricted (Pi j) (L j) (A j) {θ | R < q*X j θ} ≤ ENNReal.ofReal (η/4) := by
    refine (measure_mono (t := {θ | ENNReal.ofReal (Real.exp R) ≤ ENNReal.ofReal (Real.exp (q*X j θ))}) fun θ hθ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_lt hθ))).trans ((meas_ge_le_lintegral_div (m q).aemeasurable (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).trans ?_)
    refine (ENNReal.div_le_div_right hq _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hp]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mpr ?_)
    have h₄ : 4*S/η ≤ Real.exp R := by
      rw [← Real.exp_log (by positivity : 0 < 4*S/η)]
      exact Real.exp_le_exp.mpr (le_max_right _ _)
    rw [div_le_iff₀ hη] at h₄
    linarith
  refine (posterior_le (h.measurableSet j) hm).trans ?_
  have h₅ : {θ | R < |X j θ|} ⊆ {θ | R < ((1 : ℚ) : ℝ)*X j θ} ∪ {θ | R < ((-1 : ℚ) : ℝ)*X j θ} := fun θ hθ => by
    rcases lt_abs.mp (show R < |X j θ| from hθ) with h' | h'
    · left
      change R < ((1 : ℚ) : ℝ)*X j θ
      rwa [Rat.cast_one,one_mul]
    · right
      change R < ((-1 : ℚ) : ℝ)*X j θ
      rwa [Rat.cast_neg,Rat.cast_one,neg_one_mul]
  refine (add_le_add ((measure_mono h₅).trans ((measure_union_le _ _).trans (add_le_add (k 1 h₁) (k (-1) h₂)))) h₃).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Expansion
end NonparametricBayes.TiltPosterior
end
