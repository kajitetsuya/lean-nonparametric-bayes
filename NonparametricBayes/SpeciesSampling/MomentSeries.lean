/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletUpdate
public import NonparametricBayes.SpeciesSampling.PitmanYorPartition
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Series of moments
The exponential generating series of the moments of a nonnegative variable. The series of a finite sum of independent variables is the product of the series. The moments of the gamma law and of the total of independent gamma variables are given.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter PowerSeries
open scoped ENNReal NNReal Nat
open NonparametricBayes.SpeciesSampling (rising)
namespace NonparametricBayes.MomentSeries

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- The exponential generating series of the moments. -/
def momentSeries (μ : Measure Ω) (X : Ω → ℝ≥0∞) : PowerSeries ℝ := PowerSeries.mk fun n => (∫⁻ ω, X ω^n ∂μ).toReal/(n ! : ℝ)

/-- All moments are finite. -/
def FiniteMoments (μ : Measure Ω) (X : Ω → ℝ≥0∞) : Prop := ∀ n : ℕ, ∫⁻ ω, X ω^n ∂μ ≠ ∞

theorem lintegral_add_pow_eq_sum_antidiagonal {μ : Measure Ω} {X Y : Ω → ℝ≥0∞} (hX : Measurable X)
    (hY : Measurable Y) (h : IndepFun X Y μ) (n : ℕ) :
    ∫⁻ ω, (X ω+Y ω)^n ∂μ = ∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : ℝ≥0∞)*((∫⁻ ω, X ω^p.1 ∂μ)*∫⁻ ω, Y ω^p.2 ∂μ) := by
  have h₁ (ω : Ω) : (X ω+Y ω)^n = ∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : ℝ≥0∞)*(X ω^p.1*Y ω^p.2) := by
    rw [(Commute.all (X ω) (Y ω)).add_pow']
    simp only [nsmul_eq_mul]
  simp only [h₁]
  have h₂ (p : ℕ × ℕ) : Measurable fun ω => X ω^p.1*Y ω^p.2 := (hX.pow_const _).mul (hY.pow_const _)
  rw [lintegral_finsetSum _ fun p _ => (h₂ p).const_mul _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lintegral_const_mul _ (h₂ p)]
  refine congrArg _ ?_
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hX.pow_const _) (hY.pow_const _)
    (h.comp (measurable_id.pow_const p.1) (measurable_id.pow_const p.2))

theorem FiniteMoments.add {μ : Measure Ω} {X Y : Ω → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) (hx : FiniteMoments μ X) (hy : FiniteMoments μ Y) :
    FiniteMoments μ fun ω => X ω+Y ω := by
  intro n
  rw [lintegral_add_pow_eq_sum_antidiagonal hX hY h]
  exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (hx _) (hy _))

theorem momentSeries_add {μ : Measure Ω} {X Y : Ω → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) (hx : FiniteMoments μ X) (hy : FiniteMoments μ Y) :
    momentSeries μ (fun ω => X ω+Y ω) = momentSeries μ X*momentSeries μ Y := by
  ext n
  rw [coeff_mul]
  simp only [momentSeries,coeff_mk]
  rw [lintegral_add_pow_eq_sum_antidiagonal hX hY h,
      ENNReal.toReal_sum fun p _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (hx _) (hy _)),Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h₁ := Finset.mem_antidiagonal.mp hp
  have h₂ : (n.choose p.1 : ℝ)*(p.1 ! : ℝ)*(p.2 ! : ℝ) = (n ! : ℝ) := by
    have h₃ := Nat.add_choose_mul_factorial_mul_factorial p.2 p.1
    rw [add_comm,h₁,mul_right_comm] at h₃
    exact_mod_cast h₃
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,← h₂]
  have h₄ : (p.1 ! : ℝ) ≠ 0 := by positivity
  have h₅ : (p.2 ! : ℝ) ≠ 0 := by positivity
  have h₆ : (n.choose p.1 : ℝ) ≠ 0 := by
    have := Nat.choose_pos (show p.1 ≤ n by omega)
    positivity
  field_simp

/-- The series of a finite sum of independent variables. -/
theorem momentSeries_sum {μ : Measure Ω} [IsProbabilityMeasure μ] {X : I → Ω → ℝ≥0∞} (hX : ∀ i, Measurable (X i)) (h : iIndepFun X μ) (hx : ∀ i, FiniteMoments μ (X i)) (s : Finset I) :
    FiniteMoments μ (fun ω => ∑ i ∈ s, X i ω) ∧ momentSeries μ (fun ω => ∑ i ∈ s, X i ω) = ∏ i ∈ s, momentSeries μ (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro n
      rcases n.eq_zero_or_pos with hn | hn
      · simp [hn]
      · simp [hn.ne']
    · ext n
      rcases n.eq_zero_or_pos with hn | hn
      · simp [momentSeries,hn]
      · simp [momentSeries,hn.ne',coeff_one]
  | insert i s hi ih =>
    have hs : Measurable fun ω => ∑ i ∈ s, X i ω := Finset.measurable_fun_sum _ fun i _ => hX i
    have h₁ : IndepFun (X i) (fun ω => ∑ i ∈ s, X i ω) μ := by
      have h₂ := (h.indepFun_finsetSum_of_notMem hX hi).symm
      convert h₂ using 1
      funext ω
      simp
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact ⟨(hx i).add (hX i) hs h₁ ih.1,by rw [momentSeries_add (hX i) hs h₁ (hx i) ih.1,ih.2]⟩

theorem rising_succ (x : ℝ) (n : ℕ) : rising x (n+1) = x*rising (x+1) n := by
  unfold rising
  rw [Finset.prod_range_succ',mul_comm]
  refine congrArg₂ _ (by simp) (Finset.prod_congr rfl fun i _ => ?_)
  push_cast
  ring

theorem gamma_moment_pos_eq (n : ℕ) : ∀ {a : ℝ≥0}, 0 < a → ∫⁻ x, ENNReal.ofReal x^n ∂gammaCell a =
    ENNReal.ofReal (rising a n) := by
  induction n with
  | zero => intro a _; simp [rising]
  | succ n ih =>
    intro a ha
    have hp : (0 : ℝ) < a := by exact_mod_cast ha
    have hm : Measurable fun x : ℝ => ENNReal.ofReal x^n := measurable_id.ennreal_ofReal.pow_const n
    have hd : Measurable fun x : ℝ => ENNReal.ofReal (x/a) := (measurable_id.div_const _).ennreal_ofReal
    have h := ih (a := a+1) (by positivity)
    rw [← withDensity_gammaCell_eq_gammaCell ha,lintegral_withDensity_eq_lintegral_mul _ hd hm] at h
    rw [rising_succ,ENNReal.ofReal_mul hp.le]
    push_cast at h
    rw [← h,← lintegral_const_mul _ (hd.mul hm)]
    refine lintegral_congr fun x => ?_
    rw [Pi.mul_apply,← mul_assoc,← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne',pow_succ']

/-- The moments of a gamma law. The parameter zero is allowed. -/
theorem gamma_moment_eq (n : ℕ) (a : ℝ≥0) : ∫⁻ x, ENNReal.ofReal x^n ∂gammaCell a =
    ENNReal.ofReal (rising a n) := by
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    have hm : Measurable fun x : ℝ => ENNReal.ofReal x^n := measurable_id.ennreal_ofReal.pow_const n
    rw [gammaCell,ite_eq_left rfl,lintegral_dirac' _ hm]
    cases n with
    | zero => simp [rising]
    | succ n => rw [rising_succ]; simp
  · exact gamma_moment_pos_eq n (pos_iff_ne_zero.mpr ha)

/-- A function of the proportions and a power of the total have a product mean. -/
theorem lintegral_pi_gammaCell_eq [Fintype I] (a : I → ℝ≥0) {h : (I → ℝ) → ℝ≥0∞} (hh : Measurable h)
    (n : ℕ) :
    ∫⁻ x, h (proportions x)*ENNReal.ofReal (∑ i, x i)^n ∂(Measure.pi fun i => gammaCell (a i)) = (∫⁻ p, h p ∂dirichletLaw a)*ENNReal.ofReal (rising (∑ i, a i : ℝ≥0) n) := by
  have hs : Measurable fun x : I → ℝ => ∑ i, x i := by fun_prop
  have hq : Measurable fun x : ℝ => ENNReal.ofReal x^n := measurable_id.ennreal_ofReal.pow_const n
  have hi := (indepFun_proportions a).comp hh hq
  have he : ∫⁻ x : I → ℝ, ENNReal.ofReal (∑ i, x i)^n ∂(Measure.pi fun i => gammaCell (a i)) = ENNReal.ofReal (rising (∑ i, a i : ℝ≥0) n) := by
    rw [← lintegral_map hq hs,map_sum_eq_gammaCell]
    exact gamma_moment_eq n _
  rw [dirichletLaw,lintegral_map hh measurable_proportions,← he]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hh.comp measurable_proportions) (hq.comp hs) hi

end NonparametricBayes.MomentSeries
