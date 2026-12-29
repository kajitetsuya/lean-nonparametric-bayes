/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.CoxRate
import NonparametricBayes.Survival.CoxJointLimit
import NonparametricBayes.Survival.CoxStudy

/-! # The limit theorems in the Cox model with censoring
Theorems 1, 2, and 3 of Ning and Castillo, arXiv:2205.12489v3, for data from the Cox model with censoring given the covariate. The conditions on the rates in the general theorems follow from the conditions (P) and (20) of the paper.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter unitInterval
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.CoxModel
open CoxJointLimit HazardPath CoxMarginal CoxFamily CoxMoments CoxSequence CoxTypicality CoxTightness CoxDonsker CoxRate CoxPoint CoxStudy CoxExpansion CoxLevels LimitTransfer HazardDonsker

/-- The rate in the supremum norm in the condition (P). -/
def uniformRate (β : ℝ) (K : ℕ → ℕ) (ε : ℕ → ℝ) (n : ℕ) : ℝ := ε n*(√2)^(K n)+(2 : ℝ)^(-(β*K n))

/-- The conditions on the rates in (P) and (20) of the paper. The depth K n is L n + 1 in the notation of the paper. -/
structure Rates (β : ℝ) (K : ℕ → ℕ) (ε : ℕ → ℝ) : Prop where
  rate_pos : ∀ n, 0 < ε n
  depth : Tendsto K atTop atTop
  small_depth : Tendsto (fun n : ℕ => (K n : ℝ)/(√(n : ℝ)*ε n)) atTop (𝓝 0)
  inverse : Tendsto (fun n => (K n : ℝ)^2*ε n) atTop (𝓝 0)
  square : Tendsto (fun n : ℕ => √(n : ℝ)*ε n^2*K n) atTop (𝓝 0)
  bias : Tendsto (fun n : ℕ => √(n : ℝ)*ε n*((2 : ℝ)^(K n))⁻¹*(K n : ℝ)^(5/2 : ℝ)) atTop (𝓝 0)
  uniform : Tendsto (fun n => uniformRate β K ε n*(K n : ℝ)^2) atTop (𝓝 0)

/-- The conditions on the rates in the structures Scheme, Fine, and Regularity. -/
theorem Rates.scheme_fine_regularity_conditions {β : ℝ} {K : ℕ → ℕ} {ε : ℕ → ℝ} (h : Rates β K ε)
    {r : ℝ} (hr : 0 ≤ r) :
    (Tendsto ε atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => √(n : ℝ)*ε n^2) atTop (𝓝 0) ∧ (∀ᶠ n : ℕ in atTop, 1 ≤ √(n : ℝ)*ε n)) ∧
    (Tendsto (fun n => r*uniformRate β K ε n) atTop (𝓝 0) ∧ (∀ᶠ n : ℕ in atTop, (K n : ℝ)*2^(K n) ≤ 1^2*n) ∧ Tendsto (fun n => ε n*K n) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => √(n : ℝ)*ε n*((2 : ℝ)^(K n))⁻¹*K n) atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => √(n : ℝ)*ε n*((2 : ℝ)^(K n))⁻¹) atTop (𝓝 0)) ∧
    (∀ᶠ n in atTop, ε n*(√2)^(K n) ≤ 1) ∧ ∀ᶠ n in atTop, r*uniformRate β K ε n*K n ≤ 1 := by
  have hK : ∀ᶠ n in atTop, (1 : ℝ) ≤ K n := (h.depth.eventually_ge_atTop 1).mono fun n hn => by exact_mod_cast hn
  have hv (n : ℕ) : 0 ≤ (2 : ℝ)^(-(β*K n)) := Real.rpow_nonneg zero_le_two _
  have hu (n : ℕ) : 0 ≤ uniformRate β K ε n := add_nonneg (mul_nonneg ((h.rate_pos n).le) (by positivity)) (hv n)
  -- a nonnegative sequence that is smaller than a null sequence
  have key {f g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0)) (h₀ : ∀ n, 0 ≤ f n) (h₁ : ∀ᶠ n in atTop, f n ≤ g n) : Tendsto f atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg (Eventually.of_forall h₀) h₁
  have a₁ : Tendsto (fun n => ε n*K n) atTop (𝓝 0) := key h.inverse (fun n => mul_nonneg ((h.rate_pos n).le) (Nat.cast_nonneg _)) (hK.mono fun n hn => by
    have := mul_le_mul_of_nonneg_right (le_self_pow₀ hn two_ne_zero) ((h.rate_pos n).le)
    linarith)
  have a₂ : Tendsto ε atTop (𝓝 0) := key a₁ (fun n => (h.rate_pos n).le) (hK.mono fun n hn => le_mul_of_one_le_right ((h.rate_pos n).le) hn)
  have a₃ : Tendsto (fun n : ℕ => √(n : ℝ)*ε n^2) atTop (𝓝 0) := key h.square (fun n => by positivity) (hK.mono fun n hn => le_mul_of_one_le_right (by positivity) hn)
  have p (n : ℕ) : 0 ≤ √(n : ℝ)*ε n*((2 : ℝ)^(K n))⁻¹ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ((h.rate_pos n).le)) (by positivity)
  have a₄ : Tendsto (fun n : ℕ => √(n : ℝ)*ε n*((2 : ℝ)^(K n))⁻¹*K n) atTop (𝓝 0) := key h.bias (fun n => mul_nonneg (p n) (Nat.cast_nonneg _)) (hK.mono fun n hn => by
    refine mul_le_mul_of_nonneg_left ?_ (p n)
    conv_lhs => rw [← Real.rpow_one (K n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  have a₅ : Tendsto (fun n : ℕ => √(n : ℝ)*ε n*((2 : ℝ)^(K n))⁻¹) atTop (𝓝 0) := key a₄ p (hK.mono fun n hn => le_mul_of_one_le_right (p n) hn)
  have a₆ : Tendsto (uniformRate β K ε) atTop (𝓝 0) := key h.uniform hu (hK.mono fun n hn => le_mul_of_one_le_right (hu n) (one_le_pow₀ hn))
  have a₇ : Tendsto (fun n => r*uniformRate β K ε n*K n) atTop (𝓝 0) := by
    have t := h.uniform.const_mul r
    rw [mul_zero] at t
    refine key t (fun n => mul_nonneg (mul_nonneg hr (hu n)) (Nat.cast_nonneg _)) (hK.mono fun n hn => ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hn two_ne_zero) (mul_nonneg hr (hu n))
  have a₈ : ∀ᶠ n in atTop, ε n*(√2)^(K n) ≤ 1 := (a₆.eventually (ge_mem_nhds one_pos)).mono fun n hn => (le_add_of_nonneg_right (hv n)).trans hn
  have a₉ : ∀ᶠ n : ℕ in atTop, (K n : ℝ) ≤ √(n : ℝ)*ε n := by
    filter_upwards [h.small_depth.eventually (ge_mem_nhds one_pos),eventually_gt_atTop 0] with n h₁ h₂
    exact (div_le_one (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h₂)) (h.rate_pos n))).mp h₁
  refine ⟨⟨a₂,a₃,?_⟩,⟨?_,?_,a₁,a₄,a₅⟩,a₈,a₇.eventually (ge_mem_nhds one_pos)⟩
  · filter_upwards [a₉,hK] with n h₁ h₂ using h₂.trans h₁
  · simpa using a₆.const_mul r
  · filter_upwards [a₈,a₉,hK] with n h₁ h₂ h₃
    have hε := (h.rate_pos n).le
    have q₁ : 1 ≤ √(n : ℝ)*ε n := h₃.trans h₂
    have q₂ : ε n^2*2^(K n) ≤ 1 := by
      have := pow_le_one₀ (n := 2) (by positivity) h₁
      rwa [mul_pow,← pow_mul,mul_comm (K n) 2,pow_mul,Real.sq_sqrt zero_le_two] at this
    have q₃ : √(n : ℝ)^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have q₄ : (K n : ℝ) ≤ n*ε n^2 := by
      calc (K n : ℝ) ≤ √(n : ℝ)*ε n := h₂
        _ ≤ (√(n : ℝ)*ε n)*(√(n : ℝ)*ε n) := le_mul_of_one_le_left (by positivity) q₁
        _ = √(n : ℝ)^2*ε n^2 := by ring
        _ = _ := by rw [q₃]
    calc (K n : ℝ)*2^(K n) ≤ n*ε n^2*2^(K n) := mul_le_mul_of_nonneg_right q₄ (by positivity)
      _ = n*(ε n^2*2^(K n)) := by ring
      _ ≤ n*1 := mul_le_mul_of_nonneg_left q₂ (Nat.cast_nonneg n)
      _ = _ := by ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {th : ∀ n, Θ n → V} {lam : ∀ n, Θ n → ℝ → ℝ} {A : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {θ₀ : V} {l₀ : ℝ → ℝ} {C m L c κ F S D β B R M₁ D₁ : ℝ} {ε ζ : ℕ → ℝ} {Q : Measure V} {T G : ProbabilityTheory.Kernel V ℝ} [IsProbabilityMeasure Q] [ProbabilityTheory.IsMarkovKernel T] [ProbabilityTheory.IsMarkovKernel G]

/-- Ning and Castillo, Theorem 1, in the Cox model, for a finite family of functionals. -/
theorem bernstein_von_mises_finite {J : Type*} [Finite J] [Nonempty J]
    (hm : Model Q T G θ₀ l₀ c M₁ D₁)
      (h : Scheme Pi th lam A K θ₀ l₀ (population θ₀ (law Q T G)) C m L c κ ε) {x : J → Index V}
        (hx : ∀ t, Admissible K l₀ (population θ₀ (law Q T G)) ε (x t).1 (x t).2.1 (x t).2.2)
    (hc : Conditions (law Q T G) Pi th lam A K (population θ₀ (law Q T G)) (univ : Set J) x) :
    ∃ q : Measure (LInf J), GaussianLimit (fun s t => covariance l₀ (population θ₀ (law Q T G)) (x s) (x t)) q ∧
      ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => law Q T G) {d | η < distance (TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n))) (fun θ => values θ₀ l₀ (population θ₀ (law Q T G)) d x (th n θ) (lam n θ)) q}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_law (Q := Q) (F := T) (G := G)
  exact CoxJointLimit.bernstein_von_mises_finite hm.design (hm.compensated h.measurable_true) h hx
      hc

/-- Ning and Castillo, Theorem 2, in the Cox model. -/
theorem bernstein_von_mises_joint {k : ℕ} (hm : Model Q T G θ₀ l₀ c M₁ D₁)
    (h : Scheme Pi th lam A K θ₀ l₀ (population θ₀ (law Q T G)) C m L c κ ε)
      (hf : Fine lam A K l₀ F S ε ζ) (e : Fin k → V)
    (hc : Conditions (law Q T G) Pi th lam A K (population θ₀ (law Q T G)) (dyadic k) (functionalAt l₀ (population θ₀ (law Q T G)) e)) (hl : Levels (law Q T G) Pi th lam A K l₀ (population θ₀ (law Q T G)) R) :
    ∃ q : Measure (LInf (Point k)), GaussianLimit (fun s t => covariance l₀ (population θ₀ (law Q T G)) (functionalAt l₀ (population θ₀ (law Q T G)) e s) (functionalAt l₀ (population θ₀ (law Q T G)) e t)) q ∧ (∀ᵐ z ∂q, Continuous fun s : I => z (instant s)) ∧
      ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => law Q T G) {d | η < distance (TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n))) (fun θ => joint (K n) θ₀ l₀ (population θ₀ (law Q T G)) e d (th n θ) (lam n θ)) q}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_law (Q := Q) (F := T) (G := G)
  exact CoxDonsker.bernstein_von_mises_joint hm.design (hm.compensated h.measurable_true) h hf e hc
      hl

/-- Ning and Castillo, Theorem 3, in the Cox model. -/
theorem hazardRate_contraction_sup (hm : Model Q T G θ₀ l₀ c M₁ D₁)
    (h : Scheme Pi th lam A K θ₀ l₀ (population θ₀ (law Q T G)) C m L c κ ε)
      (hf : Fine lam A K l₀ F S ε ζ) (hr : Regularity K l₀ D β B ε ζ)
    (hc : ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => law Q T G) {d | TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n)) (A n) < ENNReal.ofReal (1-η)}) atTop (𝓝 0)) (hl : Levels (law Q T G) Pi th lam A K l₀ (population θ₀ (law Q T G)) R)
    (z : V) {Mn : ℕ → ℝ} (hMn : Tendsto Mn atTop atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => law Q T G) {d | ENNReal.ofReal η < TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n)) {θ | ∃ x ∈ Ioc (0 : ℝ) 1, Mn n*rate β n (K n) (ε n) < |link (th n θ) z*lam n θ x-link θ₀ z*l₀ x|}}) atTop (𝓝 0) := by
  have := isProbabilityMeasure_law (Q := Q) (F := T) (G := G)
  exact CoxRate.hazardRate_contraction_sup hm.design (hm.compensated h.measurable_true) h hf hr hc
      hl z hMn hη

end NonparametricBayes.CoxModel
