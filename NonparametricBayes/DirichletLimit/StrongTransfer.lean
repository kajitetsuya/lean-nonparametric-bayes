/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.StrongCenter
public import NonparametricBayes.DirichletLimit.MaximalCdf
public import NonparametricBayes.DirichletLimit.EmpiricalBridgeRate
public import NonparametricBayes.DirichletLimit.GridEvents

/-! # Almost sure approximation with the true cdf as time argument
GV (2017), Theorem 12.5, pp. 366–367, Both centerings use one sequence of posterior draws, one Kiefer process, and one almost sure event.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {K : UnitTime × ℝ≥0 → Ω → ℝ} {F : Generator Ω}
    {α : Measure ℝ} [IsFiniteMeasure α] {P : Measure ℝ} [IsProbabilityMeasure P]

def strongConstant (a C : ℝ) := rateConstant a + 68*√(C+2) + a*2

def centeredAt (α : Measure ℝ) {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (mean : Bool) :=
  if mean then posteriorMean α x t else (empiricalCdf x t:ℝ)

theorem strongConstant_nonneg {a C : ℝ} (ha : 0 ≤ a) : 0 ≤ strongConstant a C := by
  have hr := rateConstant_nonneg ha
  unfold strongConstant
  positivity

theorem either_penalty_le {n : ℕ} (hn : 2 ≤ n) (h₁ : 1 ≤ log n) (h₂ : 1 ≤ loglog n)
    (x : Fin n → ℝ) (t : ℝ) (mean : Bool) :
    √(n:ℝ)*|centeredAt α x t mean-(empiricalCdf x t:ℝ)| ≤
      α.real univ*2*strongRate n := by
  cases mean
  · have h := strongRate_nonneg n
    simp only [centeredAt,Bool.false_eq_true,↓reduceIte,sub_self,abs_zero,mul_zero]
    positivity
  have hh := overhead_le (a := α.real univ) (b := 0) measureReal_nonneg le_rfl hn h₁ h₂
  simp only [zero_mul,add_zero] at hh
  exact (center_penalty_le (by omega : 0 < n) x t).trans hh

def StrongAt (α : Measure ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (K : UnitTime × ℝ≥0 → Ω → ℝ) (F : Generator Ω) (D : ℝ)
    (x : ℕ → ℝ) (ω : Ω) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ mean : Bool, ∀ t : ℝ,
    |√(n:ℝ)*(cdf (F n (observed x n) ω) t - centeredAt α (observed x n) t mean) -
      bridge K n (populationCdf P t) ω| ≤ D * strongRate n

theorem triangle (a b d g h r : ℝ) :
    |r*(a-b)-g| ≤ |r*(a-d)-h| + |h-g| + |r| * |b-d| := by
  rw [← abs_mul,show r*(a-b)-g = (r*(a-d)-h)+(h-g)-r*(b-d) by ring]
  exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

theorem ae_strongAt_strongConstant {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]
    (h : Approximates α Q K F) {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |(empiricalCdf (observed x n) t:ℝ)-(populationCdf P t:ℝ)| ≤ C*frequency n) :
    ∀ᵐ z ∂μ.prod Q, StrongAt α P K F (strongConstant (α.real univ) C) z.1 z.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae (ae_eventually_deviation_le_rateConstant h),
    Measure.quasiMeasurePreserving_snd.ae (ae_eventually_abs_bridge_le_sqrt h.1)] with z hz hd hm
  unfold StrongAt
  filter_upwards [hz,hd,hm,eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    loglog_tendsto.eventually (eventually_ge_atTop 1)] with n h₁ h₂ h₃ hn hl ht
  intro mean t
  let x := observed z.1 n
  have hu := (abs_le_deviation K F x z.2 t).trans (h₂ x)
  have hv := (h₃ _ _ _ (h₁ t)).trans (chain_rate_le (by omega : 0 < n) ht hc)
  have hw := either_penalty_le (α := α) hn hl ht x t mean
  refine (triangle _ _ (empiricalCdf x t:ℝ) _ (bridge K n (empiricalCdf x t) z.2) _).trans ?_
  rw [abs_of_nonneg (sqrt_nonneg _),strongConstant,add_mul,add_mul]
  exact add_le_add (add_le_add hu hv) hw

end NonparametricBayes.KieferCoupling
