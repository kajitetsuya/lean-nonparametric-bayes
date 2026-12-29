/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.PosteriorFloor
public import NonparametricBayes.GaussianProcess.NormalProduct

/-! # A signal observed only once
GV (2017), Theorem 11.23, p. 323. The remaining data may provide
arbitrarily precise information about a nuisance parameter. As
long as the first observation has positive noise uniformly, the
posterior retains a fixed mass on each bounded positive-prior
signal set whenever that observation stays in a fixed interval.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
namespace NonparametricBayes

def singleFloor (B : ℝ) := ENNReal.ofReal (exp (-((1+B)^2/2)))

theorem singleFloor_pos (B : ℝ) : 0 < singleFloor B :=
  ENNReal.ofReal_pos.mpr (exp_pos _)

theorem singleFloor_mul_gaussianPDF_le_gaussianPDF {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) {B x z : ℝ}
    (hx : |x| ≤ 1) (hz : |z| ≤ B) (y : ℝ) :
    singleFloor B * gaussianPDF y v x ≤ gaussianPDF z v x := by
  have he := (abs_sub x z).trans (add_le_add hx hz)
  have hs : (x-z)^2 ≤ (1+B)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hp := zero_lt_one.trans_le hv
  have h₁ : (x-z)^2/(2*v) ≤ (1+B)^2/2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (1+B))]
  have h₂ : -(x-y)^2/(2*v) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [singleFloor,gaussianPDF,gaussianPDF,← ENNReal.ofReal_mul (exp_pos _).le,
    gaussianPDFReal,gaussianPDFReal,mul_left_comm,← exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  simp only [neg_div] at h₂ ⊢
  linarith

theorem singleFloor_le_measure_gaussianReal {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) {B z : ℝ}
    (hz : |z| ≤ B) (y : ℝ) {D : Set ℝ} (hD : MeasurableSet D)
    (hd : ∀ x ∈ D, |x| ≤ 1) :
    singleFloor B * gaussianReal y v D ≤ gaussianReal z v D := by
  have hp : v ≠ 0 := NNReal.coe_ne_zero.mp (zero_lt_one.trans_le hv).ne'
  rw [gaussianReal_of_var_ne_zero _ hp,gaussianReal_of_var_ne_zero _ hp,
    withDensity_apply _ hD,withDensity_apply _ hD,
    ← lintegral_const_mul' _ _ (show singleFloor B ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact setLIntegral_mono' hD fun x hx => singleFloor_mul_gaussianPDF_le_gaussianPDF hv (hd x hx) hz
      y

variable {Y V : Type*} [MeasurableSpace Y] [MeasurableSpace V]

theorem singleFloor_le {v : ℝ≥0} (hv : 1 ≤ (v:ℝ)) {B z : ℝ}
    (hz : |z| ≤ B) (y : ℝ) (ρ : Measure Y) [SFinite ρ]
    {D : Set (ℝ × Y)} (hD : MeasurableSet D) (hd : D ⊆ {p | |p.1| ≤ 1}) :
    singleFloor B * ((gaussianReal y v).prod ρ) D ≤ ((gaussianReal z v).prod ρ) D := by
  rw [Measure.prod_apply_symm hD,Measure.prod_apply_symm hD,
    ← lintegral_const_mul' _ _ (show singleFloor B ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact lintegral_mono fun u => singleFloor_le_measure_gaussianReal hv hz y
    (measurable_prodMk_right hD) (fun x hx => hd (show (x,u) ∈ D from hx))

theorem IsPosterior.single_observation_le {γ : Measure ℝ} [IsProbabilityMeasure γ]
    {ν : Measure V} [IsFiniteMeasure ν]
    {K : Kernel (ℝ × V) (ℝ × Y)} [IsMarkovKernel K]
    {R : Kernel (ℝ × Y) (ℝ × V)} [IsMarkovKernel R]
    (hR : IsPosterior (γ.prod ν) K R) {P : Measure (ℝ × Y)} (hp : P ≪ K ∘ₘ γ.prod ν)
    (h : ∀ᵐ s ∂ν, ∃ (v : ℝ≥0) (ρ : Measure Y), 1 ≤ (v:ℝ) ∧ IsProbabilityMeasure ρ ∧
      ∀ z, K (z,s) = (gaussianReal z v).prod ρ)
    {A : Set ℝ} (ha : MeasurableSet A) {B : ℝ} (hb : ∀ z ∈ A, |z| ≤ B) :
    P {p | |p.1| ≤ 1} ≤ P {p | singleFloor B * γ A ≤ R p (A ×ˢ univ)} := by
  refine hR.product_floor_le hp ha (measurableSet_le (by fun_prop) measurable_const) ?_
  filter_upwards [h] with s hs
  obtain ⟨v,ρ,hv,hρ,hk⟩ := hs
  intro z hz y D hD hd
  rw [hk,hk]
  exact singleFloor_le hv (hb z hz) y ρ hD hd

end NonparametricBayes
