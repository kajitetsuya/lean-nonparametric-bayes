/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.FirstPick
public import NonparametricBayes.SpeciesSampling.MomentConvolution
public import NonparametricBayes.SpeciesSampling.RandomMixture

/-! # Mixtures of independent Pitman–Yor processes
GV (2017), Proposition 14.35, last assertion, p. 467. If `P₁,…,P_K` are independent Pitman–Yor processes with the same discount `σ`, nonnegative numbers `M₁,…,M_K` with a positive sum as concentrations, and the same center measure, and `W` is an independent Dirichlet vector with parameters `M₁,…,M_K`, then `∑ W_i*P_i` is a Pitman–Yor process with discount `σ` and concentration `∑ M_i`. The discount is in `[0,1)`, and the center measure can have atoms. Some of the numbers `M_i` can be zero. The weights of these components are zero, and the formal statement uses the concentration one for them.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter PowerSeries
open scoped ENNReal NNReal Nat
open NonparametricBayes.RandomMoments (total measurable_total total_le law_ext_moments)
open NonparametricBayes.MomentSeries
open NonparametricBayes.RandomMixture
namespace NonparametricBayes.SpeciesSampling

variable {S : Type*} [MeasurableSpace S]

/-- The parameters with a given positive concentration. Other values are replaced by one. -/
def withConcentration (s : StickParameters) (M : ℝ) : StickParameters where
  discount := s.discount
  concentration := if 0 < M then M else 1
  range := s.range
  lower := by have := s.range.1; split_ifs <;> linarith

theorem concentration_eq_of_pos (s : StickParameters) {M : ℝ} (hM : 0 < M) :
    (withConcentration s M).concentration = M := ite_eq_left hM

theorem advance_eq_withConcentration (s : StickParameters) {M : ℝ} (hM : 0 < M) :
    advance (withConcentration s M) 1 = withConcentration s (M+s.discount) := by
  have h : 0 < M+s.discount := add_pos_of_pos_of_nonneg hM s.range.1
  unfold advance withConcentration
  simp only [ite_eq_left hM,ite_eq_left h,Nat.cast_one,one_mul]

variable (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] {h : S → ℝ≥0∞}

/-- The series of the moments of an integral, scaled by an independent gamma variable, as a function of the concentration. -/
def scaledSeries (h : S → ℝ≥0∞) (M : ℝ) : PowerSeries ℝ := cellSeries M ((withConcentration s M).law G) h

/-- The factor that does not depend on the concentration. -/
def pickSeries (h : S → ℝ≥0∞) : PowerSeries ℝ := PowerSeries.mk fun j => rising (1-s.discount) j*(∫⁻ y, h y^(j+1) ∂G).toReal/(j ! : ℝ)

theorem scaledSeries_zero (M : ℝ) : constantCoeff (scaledSeries s G h M) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,scaledSeries,cellSeries,coeff_mk]
  simp [rising,powerMean]

theorem beta_eq_rising {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j k : ℕ) : beta (a+j) (b+k)/beta a b =
    rising a j*rising b k/rising (a+b) (j+k) := by
  have h₁ := gamma_add_eq_rising ha j
  have h₂ := gamma_add_eq_rising hb k
  have h₃ := gamma_add_eq_rising (add_pos ha hb) (j+k)
  have h₄ : a+j+(b+k) = a+b+((j+k : ℕ) : ℝ) := by push_cast; ring
  unfold beta
  rw [h₄,h₁,h₂,h₃]
  have g₁ := (Real.Gamma_pos_of_pos ha).ne'
  have g₂ := (Real.Gamma_pos_of_pos hb).ne'
  have g₃ := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have g₄ : rising (a+b) (j+k) ≠ 0 := by
    intro h₅
    rw [h₅,zero_mul] at h₃
    exact (Real.Gamma_pos_of_pos (by positivity : 0 < a+b+((j+k : ℕ) : ℝ))).ne' h₃
  generalize Real.Gamma a = x at *
  generalize Real.Gamma b = y at *
  generalize Real.Gamma (a+b) = z at *
  field_simp

theorem derivative_scaledSeries_eq_C (hh : Measurable h) {B : ℝ≥0} (hB : ∀ x, h x ≤ B) {M : ℝ}
    (hM₀ : 0 ≤ M) :
    d⁄dX (scaledSeries s G h M) = C M*(pickSeries s G h*scaledSeries s G h (M+s.discount)) := by
  rcases hM₀.eq_or_lt with hM | hM
  · subst hM
    ext n
    rw [coeff_derivative,map_zero,zero_mul,map_zero,scaledSeries,cellSeries,coeff_mk,rising_succ]
    simp
  have hσ : 0 < 1-s.discount := sub_pos.mpr s.range.2
  have hb : 0 < M+s.discount := add_pos_of_pos_of_nonneg hM s.range.1
  have hG (j : ℕ) : ∫⁻ y, h y^(j+1) ∂G ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.pow_ne_top (n := j+1) (ENNReal.coe_ne_top (r := B))) ?_
    refine (lintegral_mono fun x => pow_le_pow_left (hB x) (j+1)).trans_eq ?_
    rw [lintegral_const,measure_univ,mul_one]
  ext n
  have h₁ := moment_succ_eq (withConcentration s M) G hh n
  rw [advance_eq_withConcentration s hM,concentration_eq_of_pos s hM] at h₁
  change powerMean ((withConcentration s M).law G) h (n+1) = ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ≥0∞)*(ENNReal.ofReal (beta (1-s.discount+j) (M+s.discount+(n-j : ℕ))/beta (1-s.discount) (M+s.discount))*
    ((∫⁻ y, h y^(j+1) ∂G)*powerMean ((withConcentration s (M+s.discount)).law G) h (n-j))) at h₁
  have h₂ (j : ℕ) : 0 ≤ beta (1-s.discount+j) (M+s.discount+(n-j : ℕ))/beta (1-s.discount) (M+s.discount) := (div_pos (beta_pos (by positivity) (by positivity)) (beta_pos hσ hb)).le
  have h₃ := congrArg ENNReal.toReal h₁
  rw [ENNReal.toReal_sum fun j _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (hG j) (powerMean_ne_top _ hB _)))] at h₃
  rw [coeff_derivative,coeff_C_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [scaledSeries,cellSeries,pickSeries,coeff_mk]
  rw [h₃,Finset.mul_sum,Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj₁ : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (h₂ j),beta_eq_rising hσ hb,rising_succ,Nat.add_sub_cancel' hj₁]
  have h₄ : 1-s.discount+(M+s.discount) = M+1 := by ring
  rw [h₄]
  have h₅ : (n.choose j : ℝ)*(j ! : ℝ)*((n-j) ! : ℝ) = (n ! : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj₁
  have h₆ : (((n+1) ! : ℕ) : ℝ) = ((n : ℝ)+1)*(n ! : ℝ) := by push_cast [Nat.factorial_succ]; ring
  have h₇ : rising (M+1) n ≠ 0 := (Finset.prod_pos fun i _ => by positivity).ne'
  have h₈ : (j ! : ℝ) ≠ 0 := by positivity
  have h₉ : ((n-j) ! : ℝ) ≠ 0 := by positivity
  have h₀ : (n.choose j : ℝ) ≠ 0 := by have := Nat.choose_pos hj₁; positivity
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  rw [h₆,← h₅]
  field_simp

/-- The series of a finite sum of scaled independent processes. -/
theorem scaledSeries_prod (hh : Measurable h) {B : ℝ≥0} (hB : ∀ x, h x ≤ B) {I : Type*} [Fintype I] {M : I → ℝ} (hM : ∀ i, 0 ≤ M i) :
    ∏ i, scaledSeries s G h (M i) = scaledSeries s G h (∑ i, M i) :=
  MomentConvolution.family_prod s.range.1 (fun M _ => scaledSeries_zero s G M)
      (fun _ h₁ => derivative_scaledSeries_eq_C s G hh hB h₁) Finset.univ hM

/-- Proposition 14.35, last assertion. A Dirichlet mixture of independent Pitman–Yor processes with the same discount and center measure is a Pitman–Yor process. -/
theorem mixtureLaw_eq_law {I : Type*} [Fintype I] [Nonempty I] {M : I → ℝ≥0} (hM : 0 < ∑ i, M i) :
    mixtureLaw M (fun i => (withConcentration s (M i)).law G) = (withConcentration s (∑ i, M i : ℝ≥0)).law G := by
  rw [← mixtureLaw_eq hM ((withConcentration s (∑ i, M i : ℝ≥0)).law G)]
  refine mixtureLaw_ext _ _ hM _ _ (by simp) fun h hh hB => ?_
  obtain ⟨B,hB⟩ := hB
  have h₁ := scaledSeries_prod s G hh hB fun i => (M i).coe_nonneg
  rw [← NNReal.coe_sum] at h₁
  refine h₁.trans ?_
  simp [scaledSeries]

end NonparametricBayes.SpeciesSampling
