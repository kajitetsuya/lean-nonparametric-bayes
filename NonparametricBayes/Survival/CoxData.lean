/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.RiskAverages
import NonparametricBayes.Survival.CoxDrift
import NonparametricBayes.Survival.PartialMaximum

/-! # The conditions on the data in the Cox model
GV (2017), Theorem 13.36, p. 427. For independent observations of a time, an indicator of a failure, and a bounded covariate, this file defines the limits in the conditions of the theorem for a fixed data sequence, and it proves their basic properties. `CoxAlmost` proves that the conditions hold almost surely.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxData
open RiskAverages PartialLikelihood CoxRatio CoxDrift

/-- A time, the indicator of a failure at that time, and the covariate. -/
abbrev Obs (E : Type*) := (ℝ × Bool) × E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The weight of an observation in the risk sum with a factor f(Z). -/
def weighted (β₀ : E) (f : E → ℝ) (z : Obs E) : ℝ := Real.exp (inner ℝ β₀ z.2)*f z.2

/-- The empirical risk mean. -/
def riskMean (β₀ : E) (f : E → ℝ) (n : ℕ) (ω : ℕ → Obs E) (x : ℝ) : ℝ := average ({z | x ≤ z.1.1}.indicator (weighted β₀ f)) n ω

/-- The mean of a function of the failure time over the failures up to time t. -/
def failMean (φ : ℝ → ℝ) (n : ℕ) (ω : ℕ → Obs E) (t : ℝ) : ℝ := (∑ i ∈ fails fun i : Fin n => (ω i).1, if (ω i).1.1 ≤ t then φ (ω i).1.1 else 0)/n

theorem risk_sum (β₀ : E) (f : E → ℝ) {n : ℕ} (hn : 0 < n) (ω : ℕ → Obs E) (x : ℝ) :
    ∑ i ∈ risk (fun i : Fin n => (ω i).1) x, rel (fun i : Fin n => (ω i).2) β₀ i*f (ω i).2 = n*riskMean β₀ f n ω x := by
  classical
  have n₁ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [riskMean,RiskAverages.average,mul_div_cancel₀ _ n₁,risk,Finset.sum_filter]
  exact Finset.sum_congr (Finset.ext fun _ => Iff.rfl) fun i _ => by
    by_cases h : x ≤ (ω i).1.1
    · rw [ite_eq_left h,indicator_of_mem (s := {z : Obs E | x ≤ z.1.1}) h]
      rfl
    · rw [ite_eq_right h,indicator_of_notMem (s := {z : Obs E | x ≤ z.1.1}) h]

theorem total_eq_riskMean (β₀ : E) {n : ℕ} (hn : 0 < n) (ω : ℕ → Obs E) (x : ℝ) :
    total (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) β₀ x =
      n*riskMean β₀ (fun _ => 1) n ω x := by
  rw [← risk_sum β₀ _ hn,total]
  simp only [mul_one]

theorem slope_eq_riskMean (β₀ v : E) {n : ℕ} (hn : 0 < n) (ω : ℕ → Obs E) (x : ℝ) :
    slope (fun i : Fin n => (ω i).1) (fun i : Fin n => (ω i).2) β₀ v x =
      n*riskMean β₀ (fun z => inner ℝ v z) n ω x :=
  risk_sum β₀ (fun z => inner ℝ v z) hn ω x

variable [MeasurableSpace E] [BorelSpace E]

/-- The expected risk mean. -/
def riskLimit (R : Measure (Obs E)) (β₀ : E) (f : E → ℝ) (x : ℝ) : ℝ := ∫ z, {z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ f) z ∂R

/-- The weight that restricts a function of the time to the failures. -/
def atFailure (φ : ℝ → ℝ) (z : Obs E) : ℝ := {z : Obs E | z.1.2 = true}.indicator (fun z => φ z.1.1) z

/-- The expected value of a function of the failure time over the failures up to time t. -/
def failLimit (R : Measure (Obs E)) (φ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ z, {z : Obs E | -t ≤ -z.1.1}.indicator (atFailure φ) z ∂R

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_time : Measurable fun z : Obs E => z.1.1 := measurable_fst.comp measurable_fst

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurable_reverse : Measurable fun z : Obs E => -z.1.1 := measurable_time.neg

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
theorem measurableSet_failed : MeasurableSet {z : Obs E | z.1.2 = true} := (measurable_snd.comp measurable_fst) (measurableSet_singleton true)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem failMean_eq (φ : ℝ → ℝ) (n : ℕ) (ω : ℕ → Obs E) (t : ℝ) : failMean φ n ω t = average ({z : Obs E | -t ≤ -z.1.1}.indicator (atFailure φ)) n ω := by
  rw [failMean,RiskAverages.average,fails,Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h₁ : (ω i).1.2 = true
  · by_cases h₂ : (ω i).1.1 ≤ t
    · rw [ite_eq_left h₁,ite_eq_left h₂,indicator_of_mem (s := {z : Obs E | -t ≤ -z.1.1}) (neg_le_neg h₂),atFailure,indicator_of_mem (s := {z : Obs E | z.1.2 = true}) h₁]
    · rw [ite_eq_left h₁,ite_eq_right h₂,indicator_of_notMem (s := {z : Obs E | -t ≤ -z.1.1}) fun h => h₂ (neg_le_neg_iff.mp h)]
  · rw [ite_eq_right h₁]
    refine (indicator_apply_eq_zero.mpr fun _ => ?_).symm
    exact indicator_of_notMem (s := {z : Obs E | z.1.2 = true}) h₁ _

/-- The conditions on the law of an observation. The failure times have no atoms, some observations are at risk at the time b, the mean of the score is zero at β₀, and the covariates of the observations at risk at the time b are not concentrated on a hyperplane. -/
structure Model (R : Measure (Obs E)) (β₀ : E) (a b K : ℝ) : Prop where
  times : ∀ᵐ z ∂R, z.1.1 ∈ Icc a b
  bounded : ∀ᵐ z ∂R, ‖z.2‖ ≤ K
  bound_nonneg : 0 ≤ K
  continuous : ∀ x, R {z | z.1.2 = true ∧ z.1.1 = x} = 0
  at_risk : R {z | b ≤ z.1.1} ≠ 0
  failures : R {z | z.1.2 = true} ≠ 0
  centered : ∀ v, ∫ z, {z : Obs E | z.1.2 = true}.indicator (fun z => (inner ℝ v z.2 : ℝ)) z ∂R = ∫ z, atFailure (fun x => riskLimit R β₀ (fun z => inner ℝ v z) x/riskLimit R β₀ (fun _ => 1) x) z ∂R
  spread : ∀ v : E, v ≠ 0 → ∀ c : ℝ, ¬∀ᵐ z ∂R, b ≤ z.1.1 → (inner ℝ v z.2 : ℝ) = c

variable {R : Measure (Obs E)} [IsProbabilityMeasure R] {β₀ : E} {a b K : ℝ}

theorem measurable_weighted [SecondCountableTopology E] {f : E → ℝ} (hf : Measurable f) : Measurable (weighted β₀ f) := by
  have h₁ : Measurable fun z : E => (inner ℝ β₀ z : ℝ) := (continuous_const.inner continuous_id).measurable
  exact ((Real.measurable_exp.comp h₁).mul hf).comp measurable_snd

omit [BorelSpace E] [IsProbabilityMeasure R] in
theorem ae_abs_weighted_le_exp (h : Model R β₀ a b K) {f : E → ℝ} {M : ℝ}
    (hM : ∀ z, ‖z‖ ≤ K → |f z| ≤ M) : ∀ᵐ z ∂R, |weighted β₀ f z| ≤ Real.exp (‖β₀‖*K)*M := by
  filter_upwards [h.bounded] with z hz
  rw [weighted,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hM _ hz) (abs_nonneg _) (Real.exp_pos _).le
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

omit [BorelSpace E] in
theorem abs_riskLimit_le_exp (h : Model R β₀ a b K) {f : E → ℝ} {M : ℝ}
    (hM : ∀ z, ‖z‖ ≤ K → |f z| ≤ M) (x : ℝ) : |riskLimit R β₀ f x| ≤ Real.exp (‖β₀‖*K)*M := by
  have := norm_integral_le_of_norm_le_const (f := {z : Obs E | x ≤ z.1.1}.indicator (weighted β₀ f))
      (μ := R) (C := Real.exp (‖β₀‖*K)*M)
        ((ae_abs_weighted_le_exp h hM).mono fun z hz => (norm_indicator_le_norm_self _ _).trans hz)
  rwa [probReal_univ,mul_one] at this

theorem measurable_riskLimit [SecondCountableTopology E] {f : E → ℝ} (hf : Measurable f) : Measurable (riskLimit R β₀ f) := by
  have h₁ : MeasurableSet {p : ℝ × Obs E | p.1 ≤ p.2.1.1} := measurableSet_le measurable_fst (measurable_time.comp measurable_snd)
  have h₂ : Measurable ({p : ℝ × Obs E | p.1 ≤ p.2.1.1}.indicator fun p => weighted β₀ f p.2) := ((measurable_weighted hf).comp measurable_snd).indicator h₁
  exact (h₂.stronglyMeasurable.integral_prod_right' (ν := R)).measurable

theorem riskLimit_pos (h : Model R β₀ a b K) : ∃ c : ℝ, 0 < c ∧ ∀ x ≤ b, c ≤ riskLimit R β₀ (fun _ => 1) x := by
  have m₁ (x : ℝ) : MeasurableSet {z : Obs E | x ≤ z.1.1} := measurable_time measurableSet_Ici
  refine ⟨Real.exp (-(‖β₀‖*K))*R.real {z | b ≤ z.1.1},mul_pos (Real.exp_pos _) (ENNReal.toReal_pos h.at_risk (measure_ne_top _ _)),fun x hx => ?_⟩
  have h₁ : ∫ z, {z : Obs E | b ≤ z.1.1}.indicator (fun _ => Real.exp (-(‖β₀‖*K))) z ∂R = Real.exp (-(‖β₀‖*K))*R.real {z | b ≤ z.1.1} := by
    rw [integral_indicator_const _ (m₁ b),smul_eq_mul,mul_comm]
  rw [← h₁]
  have h₂ := ae_abs_weighted_le_exp h (f := fun _ => 1) (M := 1) fun _ _ => by rw [abs_one]
  have h₃ : Measurable (weighted β₀ fun _ : E => (1 : ℝ)) := by
    have : Measurable fun z : E => (inner ℝ β₀ z : ℝ) := (continuous_const.inner continuous_id).measurable
    exact ((Real.measurable_exp.comp this).mul measurable_const).comp measurable_snd
  refine integral_mono_ae ((integrable_const _).indicator (m₁ b)) ((Integrable.of_bound h₃.aestronglyMeasurable _ h₂).indicator (m₁ x)) ?_
  filter_upwards [h.bounded] with z hz
  have k₁ : Real.exp (-(‖β₀‖*K)) ≤ weighted β₀ (fun _ => 1) z := by
    rw [weighted,mul_one,Real.exp_le_exp]
    have := (abs_le.mp (abs_real_inner_le_norm β₀ z.2)).1
    linarith [mul_le_mul_of_nonneg_left hz (norm_nonneg β₀)]
  by_cases hz' : z ∈ {z : Obs E | b ≤ z.1.1}
  · rw [indicator_of_mem hz',indicator_of_mem (s := {z : Obs E | x ≤ z.1.1}) (hx.trans hz')]
    exact k₁
  · rw [indicator_of_notMem hz']
    exact indicator_nonneg (fun z _ => mul_nonneg (Real.exp_pos _).le zero_le_one) z

/-- Continuous functions of uniformly convergent risk means converge uniformly. -/
theorem tendstoUniformlyOn_plug_in {G : ℝ × ℝ × ℝ → ℝ} (hG : ContinuousOn G {p | 0 < p.1})
    {F₀ F₁ F₂ : ℕ → ℝ → ℝ} {f₀ f₁ f₂ : ℝ → ℝ} {c M : ℝ} (hc : 0 < c)
      (h₀ : TendstoUniformly F₀ f₀ atTop) (h₁ : TendstoUniformly F₁ f₁ atTop)
        (h₂ : TendstoUniformly F₂ f₂ atTop)
    (hb₀ : ∀ x ≤ b, c ≤ f₀ x) (hb : ∀ x, |f₀ x| ≤ M ∧ |f₁ x| ≤ M ∧ |f₂ x| ≤ M) : TendstoUniformlyOn (fun n x => G (F₀ n x,F₁ n x,F₂ n x)) (fun x => G (f₀ x,f₁ x,f₂ x)) atTop (Iic b) := by
  let s : Set (ℝ × ℝ × ℝ) := Icc (c/2) (M+1) ×ˢ Icc (-(M+1)) (M+1) ×ˢ Icc (-(M+1)) (M+1)
  have hs : IsCompact s := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hs' : s ⊆ {p | 0 < p.1} := fun p hp => (half_pos hc).trans_le hp.1.1
  have hu : UniformContinuousOn G s := hs.uniformContinuousOn_of_continuous (hG.mono hs')
  have h₃ : TendstoUniformlyOn (fun n x => (F₀ n x,F₁ n x,F₂ n x)) (fun x => (f₀ x,f₁ x,f₂ x)) atTop (Iic b) := by
    have k₁ := (h₁.tendstoUniformlyOn (s := Iic b)).prodMk (h₂.tendstoUniformlyOn (s := Iic b))
    have k₂ : TendstoUniformlyOn (fun n x => (F₁ n x,F₂ n x)) (fun x => (f₁ x,f₂ x)) atTop (Iic b) := fun u hu => (k₁ u hu).diag_of_prod
    have k₃ := (h₀.tendstoUniformlyOn (s := Iic b)).prodMk k₂
    exact fun u hu => (k₃ u hu).diag_of_prod
  refine hu.comp_tendstoUniformlyOn_eventually ?_ (fun x hx => ?_) h₃
  · filter_upwards [Metric.tendstoUniformly_iff.mp h₀ _ (lt_min (half_pos hc) one_pos),Metric.tendstoUniformly_iff.mp h₁ 1 one_pos,Metric.tendstoUniformly_iff.mp h₂ 1 one_pos] with n k₀ k₁ k₂ x hx
    have g₀ := abs_lt.mp (k₀ x)
    have g₁ := abs_lt.mp (k₁ x)
    have g₂ := abs_lt.mp (k₂ x)
    have l₁ := min_le_left (c/2) 1
    have l₂ := min_le_right (c/2) 1
    have b₀ := hb₀ x hx
    have e₀ := abs_le.mp (hb x).1
    have e₁ := abs_le.mp (hb x).2.1
    have e₂ := abs_le.mp (hb x).2.2
    exact ⟨⟨by linarith [g₀.2],by linarith [g₀.1]⟩,⟨by linarith [g₁.2],by linarith [g₁.1]⟩,⟨by linarith [g₂.2],by linarith [g₂.1]⟩⟩
  · have b₀ := hb₀ x hx
    have e₀ := abs_le.mp (hb x).1
    have e₁ := abs_le.mp (hb x).2.1
    have e₂ := abs_le.mp (hb x).2.2
    exact ⟨⟨by linarith,by linarith [e₀.2]⟩,⟨by linarith [e₁.1],by linarith [e₁.2]⟩,⟨by linarith [e₂.1],by linarith [e₂.2]⟩⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Uniformly convergent functions of the time can be replaced by their limits in the sums over the failures. -/
theorem tendsto_failMean {ω : ℕ → Obs E} (hω : ∀ i, (ω i).1.1 ≤ b) {φ : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (h : TendstoUniformlyOn φ ψ atTop (Iic b)) {t L : ℝ}
      (hL : Tendsto (fun n => failMean ψ n ω t) atTop (𝓝 L)) :
        Tendsto (fun n => failMean (φ n) n ω t) atTop (𝓝 L) := by
  have h₁ : Tendsto (fun n => failMean (φ n) n ω t-failMean ψ n ω t) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hε),eventually_gt_atTop 0] with n hn hn₀
    have n₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
    rw [Real.dist_eq,sub_zero,failMean,failMean,← sub_div,abs_div,abs_of_pos n₁,div_lt_iff₀ n₁,← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ (ε/2) fun i _ => ?_)) ?_
    · split_ifs
      · have := hn _ (hω i)
        rw [Real.dist_eq,abs_sub_comm] at this
        exact this.le
      · rw [sub_self,abs_zero]
        exact (half_pos hε).le
    · rw [nsmul_eq_mul]
      have : ((fails fun i : Fin n => (ω i).1).card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have := mul_le_mul_of_nonneg_right this (half_pos hε).le
      have := mul_lt_mul_of_pos_left (half_lt_self hε) n₁
      linarith
  simpa only [sub_add_cancel,zero_add] using h₁.add hL

end NonparametricBayes.CoxData
end
