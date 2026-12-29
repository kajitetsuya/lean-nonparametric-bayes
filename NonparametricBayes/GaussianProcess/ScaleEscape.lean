/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.StationaryGrid
public import Mathlib.Probability.Distributions.Exponential

/-! # Escape probabilities for an exponential mixture of length scales
GV (2017), Theorem 11.57, pp. 345–347. Bound leakage for any
measurable sieve, by testing what its cover can capture under
large scales. For d=1 an exponential scale is the unit gamma case.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes

theorem measure_expMeasure_eq {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Ioi t) = ENNReal.ofReal (exp (-t)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hc := cdf_expMeasure_eq zero_lt_one t
  rw [ite_eq_left ht,one_mul,cdf_eq_real] at hc
  have he : (expMeasure 1).real (Ioi t) = exp (-t) := by
    rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,hc]
    ring
  rw [← he,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem mixture_leakage_le {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ν : Measure A) [SFinite ν] (P : Measure Ω) [IsProbabilityMeasure P]
    {S : Set (A × Ω)} (hs : MeasurableSet S) {T : Set A} (ht : MeasurableSet T)
    {q : ℝ≥0∞} (h : ∀ a ∈ T, P (Prod.mk a ⁻¹' S) ≤ q) :
    (1-q)*ν T ≤ ν.prod P Sᶜ := by
  rw [Measure.prod_apply hs.compl,← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral T _)
  refine setLIntegral_mono' ht fun a ha => ?_
  rw [preimage_compl,measure_compl (measurable_prodMk_left hs) (measure_ne_top _ _),measure_univ]
  exact tsub_le_tsub_left (h a ha) _

theorem exponential_leakage_margin_lt {t : ℝ} (ht : 1 ≤ t) :
    ENNReal.ofReal (exp (-(4*t))) < (1-ENNReal.ofReal (1/2)) * ENNReal.ofReal (exp (-t)) := by
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ) ≤ 1/2),
    ← ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_lt_ofReal_iff (by positivity),
    show -(4*t) = -(3*t)+ -t by ring,exp_add]
  apply mul_lt_mul_of_pos_right _ (exp_pos _)
  rw [exp_neg,← one_div,div_lt_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (3*t)]

variable {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ → Ω → ℝ}

/-- In any space controlling all evaluations, an exponential scale
mixture forces an entropy price proportional to the number of
usable grid points times the cost per point. -/
theorem SquaredExpField.sieve_tradeoff_lt (h : SquaredExpField P W)
    (u : E → Icc (0:ℝ) 1 → ℝ) (hu : ∀ x y i, |u x i - u y i| ≤ dist y x)
    (X : ℝ × Ω → E) (hx : ∀ a, ∀ᵐ ω ∂P, ∀ t, u (X (a,ω)) t = W (a*(t:ℝ)) ω)
    {S : Set E} (hs : MeasurableSet (X ⁻¹' S))
    {k : ℕ} {r t H : ℝ} (hk : 0 < k) (ht : 1 ≤ t) (hkt : 4*k ≤ t) (hr : 0 < r)
    (F : Finset E) (hf : ∀ x ∈ S, ∃ y ∈ F, dist y x ≤ r) (hF : (F.card:ℝ) ≤ exp H)
    (hp : (expMeasure 1).prod P (X ⁻¹' S)ᶜ ≤ ENNReal.ofReal (exp (-(4*t)))) :
    (1:ℝ)/2 < exp H * (boxConstant*r)^k := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  by_contra! he
  have hb (a) (ha : a ∈ Ioi t) : P (Prod.mk a ⁻¹' (X ⁻¹' S)) ≤ ENNReal.ofReal (1/2) := by
    refine (h.grid_cover_le hk (hkt.trans (le_of_lt ha)) hr u hu
      (fun ω => X (a,ω)) (hx a) F hf).trans ?_
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right hF (pow_nonneg (mul_nonneg boxConstant_pos.le hr.le) k)).trans he)
  have hh := mixture_leakage_le (expMeasure 1) P hs measurableSet_Ioi hb
  rw [measure_expMeasure_eq (zero_le_one.trans ht)] at hh
  exact (exponential_leakage_margin_lt ht).not_ge (hh.trans hp)

theorem neg_log_boxConstant_lt {t H r : ℝ} (ht : 8 ≤ t) (hr : 0 < r)
    (hs : boxConstant*r ≤ 1)
    (h : (1:ℝ)/2 < exp H * (boxConstant*r)^⌊t/4⌋₊) :
    t*(-log (boxConstant*r)) < 8*(H+log 2) := by
  have hp := mul_pos boxConstant_pos hr
  have hh := log_lt_log (by norm_num) h
  rw [log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),log_one,log_mul (exp_pos _).ne'
    (by positivity),log_exp,log_pow] at hh
  have hn : t/8 ≤ (⌊t/4⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (t/4)]
  linarith [mul_le_mul_of_nonpos_right hn (log_nonpos hp.le hs)]

end NonparametricBayes
