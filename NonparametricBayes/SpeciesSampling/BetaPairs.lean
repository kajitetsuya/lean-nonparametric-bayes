/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.StickSymmetry
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Symmetric pairs of beta breaks
GV (2017), the proof of Theorem 14.33, pp. 466–467. Two adjacent sticks with the breaks `Be(a,β)` and `Be(a,β')` have the weighted density `(x*y)^(a-1)*(1-x-y)^(β'-1)`, up to a constant, if `β-β' = a-1`. If the second break is one, the weighted law is symmetric when the first break has the law `Be(a,a-1)`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.SpeciesSampling

/-- The weighted density of two sticks, up to a constant. -/
def pairDensity (a b x y : ℝ) : ℝ≥0∞ :=
  if 0 < x ∧ 0 < y ∧ x+y < 1 then ENNReal.ofReal (x^(a-1)*y^(a-1)*(1-x-y)^(b-1)) else 0

theorem pairDensity_comm (a b x y : ℝ) : pairDensity a b x y = pairDensity a b y x := by
  unfold pairDensity
  have h : (0 < x ∧ 0 < y ∧ x+y < 1) ↔ (0 < y ∧ 0 < x ∧ y+x < 1) := by rw [add_comm x y]; tauto
  simp only [h]
  congr 2
  rw [mul_comm (x^(a-1)),sub_right_comm]

theorem measurable_pairDensity (a b : ℝ) : Measurable fun p : ℝ × ℝ => pairDensity a b p.1 p.2 := by
  unfold pairDensity
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))

theorem betaPDF_pair_eq {a b x y : ℝ} (hx : x ∈ Ioo 0 1) :
    betaPDF a (a+b-1) x*betaPDF a b (y/(1-x)) = ENNReal.ofReal (1/beta a (a+b-1))*ENNReal.ofReal (1/beta a b)*pairDensity a b x y := by
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  unfold pairDensity
  split_ifs with h
  · have h₂ : 0 < y/(1-x) := div_pos h.2.1 h₁
    have h₃ : y/(1-x) < 1 := (div_lt_one h₁).mpr (by linarith [h.2.2])
    have h₄ : 1-y/(1-x) = (1-x-y)/(1-x) := by field_simp
    have h₅ : 0 < 1-x-y := by linarith [h.2.2]
    rw [betaPDF_of_pos_lt_one hx.1 hx.2,betaPDF_of_pos_lt_one h₂ h₃,mul_assoc (1/beta a (a+b-1)),mul_assoc (1/beta a b),h₄,Real.div_rpow h.2.1.le h₁.le,Real.div_rpow h₅.le h₁.le,
      ENNReal.ofReal_mul' (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg h₁.le _)),
      ENNReal.ofReal_mul' (mul_nonneg (div_nonneg (Real.rpow_nonneg h.2.1.le _) (Real.rpow_nonneg h₁.le _)) (div_nonneg (Real.rpow_nonneg h₅.le _) (Real.rpow_nonneg h₁.le _))),
      mul_mul_mul_comm,← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg h₁.le _))]
    congr 2
    have h₆ : (1-x)^(a+b-1-1) = (1-x)^(a-1)*(1-x)^(b-1) := by
      rw [← Real.rpow_add h₁]
      congr 1
      ring
    have h₇ := (Real.rpow_pos_of_pos h₁ (a-1)).ne'
    have h₈ := (Real.rpow_pos_of_pos h₁ (b-1)).ne'
    rw [h₆]
    field_simp
  · rw [mul_zero]
    have h₂ : betaPDF a b (y/(1-x)) = 0 := by
      by_cases hy : 0 < y
      · refine betaPDF_eq_zero_of_one_le ((one_le_div h₁).mpr ?_)
        by_contra h'
        exact h ⟨hx.1,hy,by linarith⟩
      · exact betaPDF_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hy) h₁.le)
    rw [h₂,mul_zero]

theorem lintegral_mul_left_eq {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal c*∫⁻ t, g (c*t) = ∫⁻ y, g y := by
  have h := lintegral_map (μ := volume) hg (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc.ne',lintegral_smul_measure,abs_of_pos (inv_pos.mpr hc)] at h
  rw [← h,smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul hc.le,mul_inv_cancel₀ hc.ne',ENNReal.ofReal_one,one_mul]

theorem measurable_betaDensity (a b : ℝ) : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal

theorem lintegral_beta (a b : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ x, g x ∂betaMeasure a b = ∫⁻ x, betaPDF a b x*g x := by
  unfold betaMeasure
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_betaDensity a b) hg

/-- The weighted law of two adjacent sticks has a symmetric density. -/
theorem lintegral_pair (a b : ℝ) {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ s, ∫⁻ t, ENNReal.ofReal (1-s)*Φ (s,(1-s)*t) ∂betaMeasure a b ∂betaMeasure a (a+b-1) =
      ENNReal.ofReal (1/beta a (a+b-1))*ENNReal.ofReal (1/beta a b)*∫⁻ x, ∫⁻ y, pairDensity a b x y*Φ (x,y) := by
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1-p.1)*Φ (p.1,(1-p.1)*p.2) :=
    (measurable_const.sub measurable_fst).ennreal_ofReal.mul (hΦ.comp (measurable_fst.prodMk ((measurable_const.sub measurable_fst).mul measurable_snd)))
  have hpm : Measurable fun p : ℝ × ℝ => pairDensity a b p.1 p.2*Φ p := (measurable_pairDensity a b).mul hΦ
  have hfin : SFinite (betaMeasure a b) := by unfold betaMeasure; infer_instance
  rw [lintegral_beta _ _ hm.lintegral_prod_right',← lintegral_const_mul _ hpm.lintegral_prod_right']
  refine lintegral_congr fun x => ?_
  have hc : ENNReal.ofReal (1/beta a (a+b-1))*ENNReal.ofReal (1/beta a b) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  by_cases hx : x ∈ Ioo 0 1
  · have h₁ : 0 < 1-x := sub_pos.mpr hx.2
    let g (y : ℝ) : ℝ≥0∞ := betaPDF a b (y/(1-x))*Φ (x,y)
    have hΦx : Measurable fun y : ℝ => Φ (x,y) := hΦ.comp measurable_prodMk_left
    have hg : Measurable g := ((measurable_betaDensity a b).comp (measurable_id.div_const (1-x))).mul hΦx
    have hmx : Measurable fun t : ℝ => ENNReal.ofReal (1-x)*Φ (x,(1-x)*t) := hm.comp measurable_prodMk_left
    have h₂ : ∫⁻ t, ENNReal.ofReal (1-x)*Φ (x,(1-x)*t) ∂betaMeasure a b = ∫⁻ y, g y := by
      rw [lintegral_beta _ _ hmx,← lintegral_mul_left_eq h₁ hg,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun t => ?_
      change _ = _*(betaPDF a b ((1-x)*t/(1-x))*_)
      rw [mul_div_cancel_left₀ t h₁.ne',mul_left_comm]
    have h₃ : betaPDF a (a+b-1) x ≠ ∞ := ENNReal.ofReal_ne_top
    rw [h₂,← lintegral_const_mul' _ _ h₃,← lintegral_const_mul' _ _ hc]
    refine lintegral_congr fun y => ?_
    change _*(_*_) = _
    rw [← mul_assoc,betaPDF_pair_eq hx,mul_assoc]
  · have h₁ : betaPDF a (a+b-1) x = 0 := by
      by_cases h : 0 < x
      · exact betaPDF_eq_zero_of_one_le (not_lt.mp fun h' => hx ⟨h,h'⟩)
      · exact betaPDF_eq_zero_of_nonpos (not_lt.mp h)
    have h₂ (y : ℝ) : pairDensity a b x y = 0 := ite_eq_right fun h => hx ⟨h.1,by linarith [h.2.1,h.2.2]⟩
    simp only [h₁,h₂,zero_mul,lintegral_zero,mul_zero]

theorem pairSymmetric_betaMeasure_add_sub_one (a b : ℝ) :
    PairSymmetric (betaMeasure a (a+b-1)) (betaMeasure a b) := by
  intro Φ hΦ
  have hpm : Measurable fun p : ℝ × ℝ => pairDensity a b p.1 p.2*Φ p := (measurable_pairDensity a b).mul hΦ
  refine (lintegral_pair a b (Φ := fun p => Φ p.swap) (hΦ.comp measurable_swap)).trans (Eq.trans ?_ (lintegral_pair a b hΦ).symm)
  refine congrArg _ ?_
  refine Eq.trans ?_ (lintegral_lintegral_swap (f := fun x y => pairDensity a b x y*Φ (x,y)) hpm.aemeasurable).symm
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [pairDensity_comm]
  rfl

theorem pairSymmetric_betaMeasure_sub_one (a : ℝ) :
    PairSymmetric (betaMeasure a (a-1)) (Measure.dirac 1) := by
  intro Φ hΦ
  let D (x : ℝ) : ℝ≥0∞ := if 0 < x ∧ x < 1 then ENNReal.ofReal (1/beta a (a-1)*(x^(a-1)*(1-x)^(a-1))) else 0
  have hD (x : ℝ) : betaPDF a (a-1) x*ENNReal.ofReal (1-x) = D x := by
    unfold D
    split_ifs with h
    · rw [betaPDF_of_pos_lt_one h.1 h.2,← ENNReal.ofReal_mul' (by linarith [h.2])]
      congr 1
      have h₁ : (1-x)^(a-1) = (1-x)^(a-1-1)*(1-x) := by
        rw [← Real.rpow_add_one (by linarith [h.2])]
        congr 1
        ring
      rw [h₁]
      ring
    · have h₁ : betaPDF a (a-1) x = 0 := by
        by_cases h' : 0 < x
        · exact betaPDF_eq_zero_of_one_le (not_lt.mp fun h'' => h ⟨h',h''⟩)
        · exact betaPDF_eq_zero_of_nonpos (not_lt.mp h')
      rw [h₁,zero_mul]
  have hDs (x : ℝ) : D (1-x) = D x := by
    unfold D
    have h : (0 < 1-x ∧ 1-x < 1) ↔ (0 < x ∧ x < 1) := ⟨fun h => ⟨by linarith [h.2],by linarith [h.1]⟩,fun h => ⟨by linarith [h.2],by linarith [h.1]⟩⟩
    simp only [h,sub_sub_cancel]
    congr 3
    exact mul_comm _ _
  have hm (Ψ : ℝ × ℝ → ℝ≥0∞) (hΨ : Measurable Ψ) : ∫⁻ s, ∫⁻ t, ENNReal.ofReal (1-s)*Ψ (s,(1-s)*t) ∂Measure.dirac 1 ∂betaMeasure a (a-1) = ∫⁻ x, D x*Ψ (x,1-x) := by
    have h₁ (s : ℝ) : ∫⁻ t, ENNReal.ofReal (1-s)*Ψ (s,(1-s)*t) ∂Measure.dirac 1 = ENNReal.ofReal (1-s)*Ψ (s,1-s) := by
      rw [lintegral_dirac,mul_one]
    have h₂ : Measurable fun s : ℝ => ENNReal.ofReal (1-s)*Ψ (s,1-s) :=
      (measurable_const.sub measurable_id).ennreal_ofReal.mul (hΨ.comp (measurable_id.prodMk (measurable_const.sub measurable_id)))
    simp_rw [h₁]
    rw [lintegral_beta _ _ h₂]
    refine lintegral_congr fun x => ?_
    rw [← mul_assoc,hD]
  refine (hm (fun p => Φ p.swap) (hΦ.comp measurable_swap)).trans (Eq.trans ?_ (hm Φ hΦ).symm)
  rw [← lintegral_sub_left_eq_self (fun x => D x*Φ (x,1-x)) 1]
  refine lintegral_congr fun x => ?_
  rw [hDs,sub_sub_cancel]
  rfl

theorem pairSymmetric_dirac_one (ν : Measure ℝ) [SFinite ν] :
    PairSymmetric (Measure.dirac 1) ν := by
  intro Φ hΦ
  simp [lintegral_dirac]

end NonparametricBayes.SpeciesSampling
