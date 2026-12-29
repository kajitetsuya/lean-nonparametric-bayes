/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.ArgmaxCurrentStatusRate
import NonparametricBayes.Survival.HazardExpansion

/-! # The proportion at risk
The proportion of the observations at risk differs from its mean by a term of the order 1/√n, uniformly in time. The constant does not depend on the law of the data. Castillo and van der Pas, arXiv:2005.02889v3, use this in the proofs of Theorems 2 to 4.
-/
open MeasureTheory Set EmpiricalProcess EmpiricalProcess.MonotoneDensity EmpiricalProcess.CurrentStatus
open scoped ENNReal
noncomputable section
namespace NonparametricBayes.RiskProcess
open HazardExpansion

/-- The probability to be at risk. -/
def riskMean (P : Measure (ℝ × Bool)) (x : ℝ) : ℝ := P.real {z | x ≤ z.1}

theorem riskMean_nonneg (P : Measure (ℝ × Bool)) (x : ℝ) : 0 ≤ riskMean P x := measureReal_nonneg

theorem riskMean_le (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P] (x : ℝ) : riskMean P x ≤ 1 := measureReal_le_one

theorem riskMean_antitone (P : Measure (ℝ × Bool)) [IsProbabilityMeasure P] : Antitone (riskMean P) := fun _ _ h => measureReal_mono fun _ hz => h.trans hz

/-- The constant of the bound. -/
def riskConstant : ℝ := 195*(∫⁻ u in Ioc (0 : ℝ) 1, entropyIntegrand ((((⌊8/u^2⌋₊+1)^2 : ℕ) : ℕ∞))).toReal

theorem riskConstant_nonneg : 0 ≤ riskConstant := mul_nonneg (by norm_num) ENNReal.toReal_nonneg

/-- The class of indicators of the events at risk, in the form of the bound for half-lines. -/
def riskClass (a b : ℝ) : Set (ℝ × Bool → ℝ) := (fun s z => 1*(halfLine s (-z.1)-halfLine (-b-1) (-z.1))) '' Icc (-b-1-(b-a+1)) (-b-1+(b-a+1))

theorem halfLine_neg (x y : ℝ) : halfLine (-x) (-y) = if x ≤ y then 1 else 0 := by
  by_cases h : x ≤ y
  · simp [halfLine,h]
  · simp [halfLine,h]

variable {P : Measure (ℝ × Bool)} [IsProbabilityMeasure P] {a b : ℝ} {n : ℕ}

theorem outerLIntegral_pi_le_ofReal_riskConstant (hab : a ≤ b) (hn : 0 < n) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (empProcSup P (riskClass a b)) ≤
      ENNReal.ofReal riskConstant := by
  have hv : 0 < b-a+1 := by linarith
  have h := outerLIntegral_empProcSup_weight_halfLine_le (Q := P) (T := fun z => -z.1) measurable_fst.neg (w := fun _ => 1) measurable_const zero_lt_one (fun _ => by simp) (t := -b-1) (C := (b-a+1)⁻¹) (v := b-a+1) (inv_pos.mpr hv) hv (by
    rw [inv_mul_cancel₀ hv.ne']
    exact measureReal_le_one) hn (S := riskClass a b) subset_rfl
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [riskConstant,one_mul]
  have e : √(b-a+1)⁻¹*√(b-a+1) = 1 := by rw [Real.sqrt_inv,inv_mul_cancel₀ (Real.sqrt_pos.mpr hv).ne']
  linear_combination 195*(∫⁻ u in Ioc (0 : ℝ) 1, entropyIntegrand ((((⌊8/u^2⌋₊+1)^2 : ℕ) : ℕ∞))).toReal*e

/-- For data with all times in [a,b], the error of the proportion at risk is a value of the empirical process. -/
theorem error_le (hP : ∀ᵐ z ∂P, z.1 ∈ Icc a b) (hn : 0 < n) {d : Fin n → ℝ × Bool} (hd : ∀ i, (d i).1 ∈ Icc a b) (x : ℝ) : ENNReal.ofReal (√(n : ℝ)*|atRisk d x-riskMean P x|) ≤ empProcSup P (riskClass a b) d := by
  have hr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases lt_or_ge x a with hx | hx
  · have h₁ : atRisk d x = 1 := by
      have e : ∀ i, (if x ≤ (d i).1 then (1 : ℝ) else 0) = 1 := fun i => ite_eq_left (hx.le.trans (hd i).1)
      simp only [atRisk,e]
      simp [hr.ne']
    have h₂ : riskMean P x = 1 := by
      rw [riskMean,← probReal_univ (μ := P)]
      refine measureReal_congr (hP.mono fun z hz => ?_)
      exact ⟨fun _ => trivial,fun _ => hx.le.trans hz.1⟩
    rw [h₁,h₂]
    simp
  rcases lt_or_ge b x with hb | hb
  · have h₁ : atRisk d x = 0 := by
      have e : ∀ i, (if x ≤ (d i).1 then (1 : ℝ) else 0) = 0 := fun i => ite_eq_right (not_le.mpr ((hd i).2.trans_lt hb))
      simp only [atRisk,e]
      simp
    have h₂ : riskMean P x = 0 := by
      rw [riskMean,← measureReal_empty (μ := P)]
      refine measureReal_congr (hP.mono fun z hz => ?_)
      exact ⟨fun h => absurd (hz.2.trans_lt hb) (not_lt.mpr h),fun h => h.elim⟩
    rw [h₁,h₂]
    simp
  let f : ℝ × Bool → ℝ := fun z => 1*(halfLine (-x) (-z.1)-halfLine (-b-1) (-z.1))
  have hf : f ∈ riskClass a b := ⟨-x,⟨by linarith,by linarith⟩,rfl⟩
  have e {z : ℝ × Bool} (hz : z.1 ∈ Icc a b) : f z = if x ≤ z.1 then 1 else 0 := by
    have h₁ : -b-1 = -(b+1) := by ring
    change 1*(halfLine (-x) (-z.1)-halfLine (-b-1) (-z.1)) = _
    rw [h₁,halfLine_neg,halfLine_neg,ite_eq_right (c := b+1 ≤ z.1) (by linarith [hz.2]),sub_zero,one_mul]
  have h₁ : ∫ z, f z ∂P = riskMean P x := by
    have hs : MeasurableSet {z : ℝ × Bool | x ≤ z.1} := measurableSet_le measurable_const measurable_fst
    rw [riskMean,← integral_indicator_one hs]
    refine integral_congr_ae (hP.mono fun z hz => ?_)
    rw [e hz]
    rfl
  have h₂ : empProc P f d = √(n : ℝ)*(atRisk d x-riskMean P x) := by
    rw [empProc_eq_sqrt_mul,h₁]
    simp only [e (hd _),atRisk]
    ring
  have h₃ : √(n : ℝ)*|atRisk d x-riskMean P x| = |empProc P f d| := by rw [h₂,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [h₃]
  exact le_iSup₂ (f := fun g (_ : g ∈ riskClass a b) => ENNReal.ofReal |empProc P g d|) f hf

/-- The largest error of the proportion at risk is of the order 1/√n in probability. The left side is an outer probability. -/
theorem risk_le (hab : a ≤ b) (hP : ∀ᵐ z ∂P, z.1 ∈ Icc a b) (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n => P) {d | ∃ x, r < √(n : ℝ)*|atRisk d x-riskMean P x|} ≤ ENNReal.ofReal (riskConstant/r) := by
  let μ : Measure (Fin n → ℝ × Bool) := Measure.pi fun _ : Fin n => P
  let U := measurableCover μ (empProcSup P (riskClass a b))
  have hU : Measurable U := measurable_measurableCover _ _
  have h₁ : ∀ᵐ d ∂μ, ∀ i, (d i).1 ∈ Icc a b := ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hP
  have h₂ : μ {d | ∃ x, r < √(n : ℝ)*|atRisk d x-riskMean P x|} ≤ μ {d | ENNReal.ofReal r ≤ U d} := by
    refine measure_mono_ae (h₁.mono fun d hd => ?_)
    rintro ⟨x,hx⟩
    exact (ENNReal.ofReal_le_ofReal hx.le).trans ((error_le hP hn hd x).trans (le_measurableCover μ _ d))
  have h₃ : ∫⁻ d, U d ∂μ ≤ ENNReal.ofReal riskConstant := by
    rw [← outerLIntegral_eq_lintegral_measurableCover]
    exact outerLIntegral_pi_le_ofReal_riskConstant hab hn
  refine h₂.trans ((meas_ge_le_lintegral_div hU.aemeasurable (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [ENNReal.ofReal_div_of_pos hr]
  exact ENNReal.div_le_div_right h₃ _

end NonparametricBayes.RiskProcess
