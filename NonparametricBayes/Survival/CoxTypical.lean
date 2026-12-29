/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.CoxData

/-! # The limits in the conditions of the Bernstein–von Mises theorem in the Cox model
GV (2017), Theorem 13.36, p. 427. The limits for a law that satisfies `CoxData.Model` are finite and continuous, and the limit of the information is positive definite. `CoxAlmost` proves that almost every data sequence satisfies the conditions `CoxRatio.Regular` and `CoxDrift.Sums`, with the maximum partial likelihood estimator as the center.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxTypical
open RiskAverages PartialLikelihood CoxRatio CoxDrift CoxData PartialMaximum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

section Limits
variable (R : Measure (Obs E)) (β₀ : E)

/-- The expected risk mean of the covariate vector. -/
def riskVector (x : ℝ) : E := ∫ z, {z : Obs E | x ≤ z.1.1}.indicator (fun z => Real.exp (inner ℝ β₀ z.2) • z.2) z ∂R

/-- The integral of a vector function of the time over the failures up to time t. -/
def failIntegral (ψ : ℝ → E) (t : ℝ) : E := ∫ z, {z : Obs E | -t ≤ -z.1.1}.indicator ({z : Obs E | z.1.2 = true}.indicator fun z => ψ z.1.1) z ∂R

/-- The variance function of the time-changed Brownian motion in the limit. -/
def varianceLimit : ℝ → ℝ := failLimit R fun x => (riskLimit R β₀ (fun _ => 1) x^2)⁻¹

/-- The limit of Breslow's estimator. -/
def hazardLimit : ℝ → ℝ := failLimit R fun x => (riskLimit R β₀ (fun _ => 1) x)⁻¹

/-- The function e in the limit W∘U-⟨V,e⟩. -/
def driftLimit : ℝ → E := failIntegral R fun x => (riskLimit R β₀ (fun _ => 1) x^2)⁻¹ • riskVector R β₀ x

/-- The variance of ⟨v,Z⟩ over the observations at risk, with the weights exp⟨β₀,Z⟩. -/
def riskVariance (v : E) (x : ℝ) : ℝ := riskLimit R β₀ (fun z => inner ℝ v z*inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x-(riskLimit R β₀ (fun z => inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x)^2

/-- The efficient information for the regression coefficient, as a quadratic form. -/
def informationLimit (v : E) : ℝ := ∫ z, atFailure (riskVariance R β₀ v) z ∂R

end Limits

variable [BorelSpace E] {R : Measure (Obs E)} [IsProbabilityMeasure R] {β₀ : E} {a b K : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
theorem inner_le (v : E) {z : E} (hz : ‖z‖ ≤ K) : |(inner ℝ v z : ℝ)| ≤ ‖v‖*K :=
    (abs_real_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))

theorem measurable_inner (v : E) : Measurable fun z : E => (inner ℝ v z : ℝ) := (continuous_const.inner continuous_id).measurable

omit [BorelSpace E] [IsProbabilityMeasure R] in
theorem ae_abs_atFailure_le (h : Model R β₀ a b K) {φ : ℝ → ℝ} {M : ℝ} (hM : ∀ x ≤ b, |φ x| ≤ M) :
    ∀ᵐ z ∂R, |atFailure φ z| ≤ M := by
  filter_upwards [h.times] with z hz
  exact (norm_indicator_le_norm_self (s := {z : Obs E | z.1.2 = true}) (fun z => φ z.1.1) z).trans (hM _ hz.2)

omit [InnerProductSpace ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
theorem measurable_atFailure {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable (atFailure (E := E) φ) := (hφ.comp measurable_time).indicator measurableSet_failed

section Finite
variable [FiniteDimensional ℝ E]

theorem integrable_vector (h : Model R β₀ a b K) (x : ℝ) : Integrable ({z : Obs E | x ≤ z.1.1}.indicator fun z => Real.exp (inner ℝ β₀ z.2) • z.2) R := by
  have m₁ : Measurable fun z : Obs E => Real.exp (inner ℝ β₀ z.2) • z.2 := (Real.measurable_exp.comp ((measurable_inner β₀).comp measurable_snd)).smul measurable_snd
  refine (Integrable.of_bound m₁.aestronglyMeasurable (Real.exp (‖β₀‖*K)*K) ?_).indicator (measurable_time measurableSet_Ici)
  filter_upwards [h.bounded] with z hz
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (inner_le β₀ hz))) hz (norm_nonneg _)
      (Real.exp_pos _).le

theorem inner_eq_riskLimit (h : Model R β₀ a b K) (v : E) (x : ℝ) : inner ℝ v (riskVector R β₀ x) =
    riskLimit R β₀ (fun z => inner ℝ v z) x := by
  rw [riskVector,← integral_inner (integrable_vector h x)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ {z : Obs E | x ≤ z.1.1}
  · simp only [indicator_of_mem hz,real_inner_smul_right,weighted]
  · simp only [indicator_of_notMem hz,inner_zero_right]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem norm_riskVector_le_exp (h : Model R β₀ a b K) (x : ℝ) : ‖riskVector R β₀ x‖ ≤
    Real.exp (‖β₀‖*K)*K := by
  have := norm_integral_le_of_norm_le_const (f := {z : Obs E | x ≤ z.1.1}.indicator fun z => Real.exp (inner ℝ β₀ z.2) • z.2) (μ := R) (C := Real.exp (‖β₀‖*K)*K) (by
    filter_upwards [h.bounded] with z hz
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (inner_le β₀ hz))) hz
        (norm_nonneg _) (Real.exp_pos _).le)
  rwa [probReal_univ,mul_one] at this

theorem measurable_vector : Measurable (riskVector R β₀) := by
  have h₁ : MeasurableSet {p : ℝ × Obs E | p.1 ≤ p.2.1.1} := measurableSet_le measurable_fst (measurable_time.comp measurable_snd)
  have m₁ : Measurable fun z : Obs E => Real.exp (inner ℝ β₀ z.2) • z.2 := (Real.measurable_exp.comp ((measurable_inner β₀).comp measurable_snd)).smul measurable_snd
  have h₂ : Measurable ({p : ℝ × Obs E | p.1 ≤ p.2.1.1}.indicator fun p => Real.exp (inner ℝ β₀ p.2.2) • p.2.2) := (m₁.comp measurable_snd).indicator h₁
  exact (h₂.stronglyMeasurable.integral_prod_right' (ν := R)).measurable

omit [InnerProductSpace ℝ E] [BorelSpace E] [IsProbabilityMeasure R] [FiniteDimensional ℝ E] [NormedAddCommGroup E] in
/-- Integrals over the failures up to time t are continuous in t. -/
theorem continuous_fail {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hR : ∀ x, R {z | z.1.2 = true ∧ z.1.1 = x} = 0) {ψ : Obs E → F} (hi : Integrable ψ R) :
    Continuous fun t : ℝ => ∫ z, {z : Obs E | -t ≤ -z.1.1}.indicator ({z : Obs E | z.1.2 = true}.indicator ψ) z ∂R := by
  have hi' := hi.indicator measurableSet_failed
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine continuousAt_of_dominated (bound := fun z => ‖{z : Obs E | z.1.2 = true}.indicator ψ z‖) (Eventually.of_forall fun s => (hi'.indicator (measurable_reverse measurableSet_Ici)).aestronglyMeasurable) (Eventually.of_forall fun s => ae_of_all _ fun z => norm_indicator_le_norm_self _ _) hi'.norm ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hR t)] with z hz
  by_cases hz₁ : z.1.2 = true
  · have hz₂ : z.1.1 ≠ t := fun h' => hz ⟨hz₁,h'⟩
    refine ContinuousAt.congr (f := fun _ => {z : Obs E | -t ≤ -z.1.1}.indicator ({z : Obs E | z.1.2 = true}.indicator ψ) z) continuousAt_const ?_
    rcases hz₂.lt_or_gt with h' | h'
    · filter_upwards [lt_mem_nhds h'] with s hs
      rw [indicator_of_mem (s := {z : Obs E | -t ≤ -z.1.1}) (neg_le_neg h'.le),indicator_of_mem (s := {z : Obs E | -s ≤ -z.1.1}) (neg_le_neg hs.le)]
    · filter_upwards [gt_mem_nhds h'] with s hs
      rw [indicator_of_notMem (s := {z : Obs E | -t ≤ -z.1.1}) fun h₁ => h'.not_ge (neg_le_neg_iff.mp h₁),indicator_of_notMem (s := {z : Obs E | -s ≤ -z.1.1}) fun h₁ => hs.not_ge (neg_le_neg_iff.mp h₁)]
  · have e (s : ℝ) : {z : Obs E | -s ≤ -z.1.1}.indicator ({z : Obs E | z.1.2 = true}.indicator ψ) z = 0 :=
      indicator_apply_eq_zero.mpr fun _ => indicator_of_notMem (s := {z : Obs E | z.1.2 = true}) hz₁ _
    simp only [e]
    exact continuousAt_const

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem continuous_failLimit (h : Model R β₀ a b K) {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ x ≤ b, |φ x| ≤ M) : Continuous (failLimit R φ) :=
  continuous_fail h.continuous (ψ := fun z => φ z.1.1) (Integrable.of_bound (hφ.comp measurable_time).aestronglyMeasurable M (h.times.mono fun _ hz => hM _ hz.2))

omit [FiniteDimensional ℝ E] in
/-- Bounds of the limits of the risk means. -/
theorem exists_limit_bounds (h : Model R β₀ a b K) : ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧
    (∀ x ≤ b, c ≤ riskLimit R β₀ (fun _ => 1) x) ∧ (∀ x, |riskLimit R β₀ (fun _ => 1) x| ≤ M) := by
  obtain ⟨c,hc,h₁⟩ := riskLimit_pos h
  have h₂ := abs_riskLimit_le_exp h (f := fun _ => 1) (M := 1) fun _ _ => by rw [abs_one]
  exact ⟨c,_,hc,by positivity,h₁,h₂⟩

theorem quotient_le {c M x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : |y| ≤ M) (k : ℕ) : |y/x^k| ≤
    M/c^k := by
  have hx₀ := hc.trans_le hx
  rw [abs_div,abs_of_pos (pow_pos hx₀ k)]
  exact div_le_div₀ ((abs_nonneg y).trans hy) hy (pow_pos hc k) (pow_le_pow_left₀ hc.le hx k)

theorem inner_eq_failLimit (h : Model R β₀ a b K) (v : E) (t : ℝ) : inner ℝ v (driftLimit R β₀ t) =
    failLimit R (fun x => riskLimit R β₀ (fun z => inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x^2)
      t := by
  have hi : Integrable (fun z : Obs E => (riskLimit R β₀ (fun _ => 1) z.1.1^2)⁻¹ • riskVector R β₀ z.1.1) R := by
    obtain ⟨c,M,hc,hM,h₁,h₂⟩ := exists_limit_bounds h
    have m₁ : Measurable (riskLimit R β₀ fun _ => 1) := measurable_riskLimit measurable_const
    refine Integrable.of_bound ((((m₁.pow_const 2).inv.smul measurable_vector).comp measurable_time)).aestronglyMeasurable ((c^2)⁻¹*(Real.exp (‖β₀‖*K)*K)) ?_
    filter_upwards [h.times] with z hz
    have h₃ := h₁ _ hz.2
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le h₃ 2))
        (norm_riskVector_le_exp h _) (norm_nonneg _) (by positivity)
  have hi' : Integrable ({z : Obs E | -t ≤ -z.1.1}.indicator ({z : Obs E | z.1.2 = true}.indicator fun z => (riskLimit R β₀ (fun _ => 1) z.1.1^2)⁻¹ • riskVector R β₀ z.1.1)) R := (hi.indicator measurableSet_failed).indicator (measurable_reverse measurableSet_Ici)
  rw [driftLimit,failIntegral,← integral_inner hi']
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ {z : Obs E | -t ≤ -z.1.1}
  · by_cases hz' : z ∈ {z : Obs E | z.1.2 = true}
    · simp only
        [indicator_of_mem hz,indicator_of_mem hz',atFailure,real_inner_smul_right,
          inner_eq_riskLimit h,inv_mul_eq_div]
    · simp only [indicator_of_mem hz,indicator_of_notMem hz',atFailure,inner_zero_right]
  · simp only [indicator_of_notMem hz,inner_zero_right]

theorem continuous_driftLimit (h : Model R β₀ a b K) : Continuous (driftLimit R β₀) := by
  let B := stdOrthonormalBasis ℝ E
  obtain ⟨c,M,hc,hM,h₁,h₂⟩ := exists_limit_bounds h
  have e : driftLimit R β₀ = fun t => ∑ i, (inner ℝ (B i) (driftLimit R β₀ t) : ℝ) • B i := funext fun t => (B.sum_repr' _).symm
  rw [e]
  refine continuous_finsetSum _ fun i _ => Continuous.smul ?_ continuous_const
  simp only [inner_eq_failLimit h]
  refine continuous_failLimit h ((measurable_riskLimit (measurable_inner _)).div ((measurable_riskLimit measurable_const).pow_const 2)) (M := Real.exp (‖β₀‖*K)*(‖B i‖*K)/c^2) fun x hx => ?_
  exact quotient_le hc (h₁ x hx) (abs_riskLimit_le_exp h (fun z hz => inner_le _ hz) x) 2

/-- The variance over the observations at risk is positive at every time x ≤ b. -/
theorem riskVariance_pos (h : Model R β₀ a b K) {v : E} (hv : v ≠ 0) {x : ℝ} (hx : x ≤ b) : 0 < riskVariance R β₀ v x := by
  obtain ⟨c,M,hc,hM,h₁,h₂⟩ := exists_limit_bounds h
  have h₃ := hc.trans_le (h₁ x hx)
  let μ := riskLimit R β₀ (fun z => inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x
  have m₁ : MeasurableSet {z : Obs E | x ≤ z.1.1} := measurable_time measurableSet_Ici
  have hi {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hM : ∀ z, ‖z‖ ≤ K → |f z| ≤ M) : Integrable ({z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ f)) R :=
    (Integrable.of_bound (measurable_weighted hf).aestronglyMeasurable _
      (ae_abs_weighted_le_exp h hM)).indicator m₁
  have hq (z : E) (hz : ‖z‖ ≤ K) : |(inner ℝ v z : ℝ)*inner ℝ v z| ≤ ‖v‖*K*(‖v‖*K) := by
    rw [abs_mul]
    exact mul_le_mul (inner_le v hz) (inner_le v hz) (abs_nonneg _)
        ((abs_nonneg _).trans (inner_le v hz))
  have i₀ := hi (f := fun _ => 1) (M := 1) measurable_const fun _ _ => by rw [abs_one]
  have i₁ := hi (measurable_inner v) fun z hz => inner_le v hz
  have m₂ : Measurable fun z : E => (inner ℝ v z : ℝ)*inner ℝ v z := (measurable_inner v).mul (measurable_inner v)
  have i₂ := hi m₂ hq
  let g : Obs E → ℝ := {z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ fun z => (inner ℝ v z-μ)^2)
  have e₁ (z : Obs E) : g z = {z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ fun z => inner ℝ v z*inner ℝ v z) z-2*μ*{z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ fun z => inner ℝ v z) z+μ^2*{z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ fun _ => 1) z := by
    by_cases hz : z ∈ {z : Obs E | x ≤ z.1.1}
    · simp only [g,indicator_of_mem hz,weighted]
      ring
    · simp only [g,indicator_of_notMem hz]
      ring
  have hg : Integrable g R := by
    have := (i₂.sub (i₁.const_mul (2*μ))).add (i₀.const_mul (μ^2))
    exact this.congr (ae_of_all _ fun z => (e₁ z).symm)
  have e₂ : ∫ z, g z ∂R = riskLimit R β₀ (fun z => inner ℝ v z*inner ℝ v z) x-2*μ*riskLimit R β₀ (fun z => inner ℝ v z) x+μ^2*riskLimit R β₀ (fun _ => 1) x := by
    simp only [e₁]
    have i₃ : Integrable (fun z => {z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ fun z => inner ℝ v z*inner ℝ v z) z-2*μ*{z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ fun z => inner ℝ v z) z) R := i₂.sub (i₁.const_mul (2*μ))
    rw [integral_add i₃ (i₀.const_mul (μ^2)),integral_sub i₂ (i₁.const_mul (2*μ)),integral_const_mul,integral_const_mul]
    rfl
  have e₃ : riskVariance R β₀ v x = (∫ z, g z ∂R)/riskLimit R β₀ (fun _ => 1) x := by
    rw [e₂,riskVariance]
    change _ = (_-2*(riskLimit R β₀ (fun z => inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x)*_+(riskLimit R β₀ (fun z => inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x)^2*_)/_
    field_simp
    ring
  have hg₀ : 0 ≤ g := fun z => indicator_nonneg (fun z _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) z
  rw [e₃]
  refine div_pos ((integral_nonneg hg₀).lt_of_ne fun h₀ => h.spread v hv μ ?_) h₃
  filter_upwards [(integral_eq_zero_iff_of_nonneg hg₀ hg).mp h₀.symm] with z hz hz'
  have h₄ : Real.exp (inner ℝ β₀ z.2)*(inner ℝ v z.2-μ)^2 = 0 := (indicator_of_mem (s := {z : Obs E | x ≤ z.1.1}) (hx.trans hz') _).symm.trans hz
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h₄).resolve_left (Real.exp_pos _).ne'))

theorem riskVariance_measurable (v : E) : Measurable (riskVariance R β₀ v) :=
  ((measurable_riskLimit ((measurable_inner v).mul (measurable_inner v))).div (measurable_riskLimit measurable_const)).sub (((measurable_riskLimit (measurable_inner v)).div (measurable_riskLimit measurable_const)).pow_const 2)

theorem information_pos (h : Model R β₀ a b K) {v : E} (hv : v ≠ 0) : 0 < informationLimit R β₀ v := by
  obtain ⟨c,M,hc,hM,h₁,h₂⟩ := exists_limit_bounds h
  have h₀ : ∀ᵐ z ∂R, 0 ≤ atFailure (riskVariance R β₀ v) z := by
    filter_upwards [h.times] with z hz
    by_cases hz' : z ∈ {z : Obs E | z.1.2 = true}
    · rw [atFailure,indicator_of_mem hz']
      exact (riskVariance_pos h hv hz.2).le
    · rw [atFailure,indicator_of_notMem hz']
  have hq (z : E) (hz : ‖z‖ ≤ K) : |(inner ℝ v z : ℝ)*inner ℝ v z| ≤ ‖v‖*K*(‖v‖*K) := by
    rw [abs_mul]
    exact mul_le_mul (inner_le v hz) (inner_le v hz) (abs_nonneg _)
        ((abs_nonneg _).trans (inner_le v hz))
  have hi : Integrable (atFailure (riskVariance R β₀ v)) R := by
    refine Integrable.of_bound (measurable_atFailure (riskVariance_measurable v)).aestronglyMeasurable (Real.exp (‖β₀‖*K)*(‖v‖*K*(‖v‖*K))/c^1) ?_
    filter_upwards [h.times] with z hz
    refine (norm_indicator_le_norm_self (s := {z : Obs E | z.1.2 = true}) (fun z => riskVariance R β₀ v z.1.1) z).trans ?_
    rw [Real.norm_of_nonneg (riskVariance_pos h hv hz.2).le]
    have k₁ := quotient_le hc (h₁ _ hz.2) (abs_riskLimit_le_exp h hq z.1.1) 1
    rw [pow_one] at k₁
    exact (sub_le_self _ (sq_nonneg _)).trans ((le_abs_self _).trans k₁)
  refine (integral_nonneg_of_ae h₀).lt_of_ne fun h₃ => h.failures (measure_eq_zero_iff_ae_notMem.mpr ?_)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h₀ hi).mp h₃.symm,h.times] with z hz hz' hz₁
  have := riskVariance_pos h hv hz'.2
  rw [atFailure,indicator_of_mem (s := {z : Obs E | z.1.2 = true}) hz₁] at hz
  exact this.ne' hz

end Finite

end NonparametricBayes.CoxTypical
end
