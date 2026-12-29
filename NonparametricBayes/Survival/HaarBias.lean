/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HaarDensity

/-! # The projection bias of Haar functions divided by the probability at risk
Castillo and van der Pas, arXiv:2005.02889v3, (11), p. 8 of the PDF, and Section 9. A step function b divided by a Lipschitz function m that is bounded away from zero is close to its projection onto the step functions of depth J, uniformly. For a Haar function of level k, the error is of the order √2^k 2^(-J). The projection has the same bound for the supremum norm and for the L² norm as the quotient.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes.HaarBias
open DyadicMean HaarDensity

/-- The conditions on the probability at risk on the unit interval. -/
structure Regular (m : ℝ → ℝ) (c C : ℝ) : Prop where
  measurable : Measurable m
  lower_pos : 0 < c
  lower : ∀ x ∈ Ioc (0 : ℝ) 1, c ≤ m x
  upper : ∀ x, |m x| ≤ 1
  constant_nonneg : 0 ≤ C
  lipschitz : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, |m x-m y| ≤ C*|x-y|

/-- The projection of b/m, extended by zero outside the unit interval. -/
def direction (J : ℕ) (m b : ℝ → ℝ) (x : ℝ) : ℝ := (Ioc (0 : ℝ) 1).indicator (cellMean J fun y => b y*(m y)⁻¹) x

variable {m b : ℝ → ℝ} {c C B : ℝ} {J : ℕ}

theorem measurable_direction (J : ℕ) (m b : ℝ → ℝ) : Measurable (direction J m b) := (measurable_cellMean J _).indicator measurableSet_Ioc

theorem Regular.inv_pos_and_inv_le_inv (h : Regular m c C) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 <
    (m x)⁻¹ ∧ (m x)⁻¹ ≤ c⁻¹ :=
  ⟨inv_pos.mpr (h.lower_pos.trans_le (h.lower x hx)),inv_anti₀ h.lower_pos (h.lower x hx)⟩

theorem Regular.inv_lipschitz_le (h : Regular m c C) {x y : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (hy : y ∈ Ioc (0 : ℝ) 1) : |(m y)⁻¹-(m x)⁻¹| ≤ C/c^2*|y-x| := by
  have px := h.lower_pos.trans_le (h.lower x hx)
  have py := h.lower_pos.trans_le (h.lower y hy)
  have e : (m y)⁻¹-(m x)⁻¹ = (m x-m y)*((m y)⁻¹*(m x)⁻¹) := by field_simp
  rw [e,abs_mul,abs_of_pos (mul_pos (inv_pos.mpr py) (inv_pos.mpr px)),abs_sub_comm y x]
  have h₁ : (m y)⁻¹*(m x)⁻¹ ≤ (c^2)⁻¹ := by
    rw [sq,mul_inv]
    exact mul_le_mul (h.inv_pos_and_inv_le_inv hy).2 (h.inv_pos_and_inv_le_inv hx).2
        (inv_pos.mpr px).le (inv_pos.mpr h.lower_pos).le
  refine (mul_le_mul (h.lipschitz x hx y hy) h₁ (mul_pos (inv_pos.mpr py) (inv_pos.mpr px)).le (mul_nonneg h.constant_nonneg (abs_nonneg _))).trans_eq ?_
  ring

theorem Regular.integrableOn_inv (h : Regular m c C) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun y => (m y)⁻¹) (cell J x) := by
  refine Measure.integrableOn_of_bounded (volume_cell_ne_top J x) h.measurable.inv.aestronglyMeasurable (M := c⁻¹) ?_
  refine (ae_restrict_iff' (measurableSet_cell J x)).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  have hy' := h.inv_pos_and_inv_le_inv (cell_unit_le hx hy)
  rw [Real.norm_eq_abs,abs_of_pos hy'.1]
  exact hy'.2

theorem direction_eq (hb : IsStep J b) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : direction J m b x = b x*cellMean J (fun y => (m y)⁻¹) x := by
  rw [direction,indicator_of_mem (s := Ioc (0 : ℝ) 1) hx,hb.cellMean_mul]

theorem direction_zero {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) : direction J m b x = 0 := indicator_of_notMem hx _

/-- The size of the projection. -/
theorem Regular.abs_direction_le (h : Regular m c C) (hb : IsStep J b) (x : ℝ) :
    |direction J m b x| ≤ abs (b x)*c⁻¹ := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [direction_eq hb hx,abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_cellMean_le (h.integrableOn_inv hx) fun y hy => ?_)
        (abs_nonneg _)
    rw [abs_of_pos (h.inv_pos_and_inv_le_inv (cell_unit_le hx hy)).1]
    exact (h.inv_pos_and_inv_le_inv (cell_unit_le hx hy)).2
  · rw [direction_zero hx,abs_zero]
    exact mul_nonneg (abs_nonneg _) (inv_pos.mpr h.lower_pos).le

/-- The projection error for the quotient. -/
theorem Regular.quotient_error_le (h : Regular m c C) (hb : IsStep J b) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) : |b x*(m x)⁻¹-direction J m b x| ≤
      abs (b x)*(C/c^2*((2 : ℝ)^J)⁻¹) := by
  rw [direction,indicator_of_mem (s := Ioc (0 : ℝ) 1) hx]
  refine hb.abs_sub_cellMean_le_abs_mul (h.integrableOn_inv hx) fun y hy =>
      (h.inv_lipschitz_le hx (cell_unit_le hx hy)).trans ?_
  exact mul_le_mul_of_nonneg_left (dist_cell_le hy) (div_nonneg h.constant_nonneg (sq_nonneg c))

/-- The projection error after multiplication by m. -/
theorem Regular.abs_sub_direction_le (h : Regular m c C) (hb : IsStep J b)
    (hb₀ : ∀ x, x ∉ Ioc (0 : ℝ) 1 → b x = 0) (hB : ∀ x, |b x| ≤ B) (x : ℝ) :
      |b x-direction J m b x*m x| ≤ B*(C/c^2*((2 : ℝ)^J)⁻¹) := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hc : 0 ≤ C/c^2*((2 : ℝ)^J)⁻¹ := mul_nonneg (div_nonneg h.constant_nonneg (sq_nonneg c)) (by positivity)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · have hp : m x ≠ 0 := (h.lower_pos.trans_le (h.lower x hx)).ne'
    have e : b x-direction J m b x*m x = (b x*(m x)⁻¹-direction J m b x)*m x := by
      rw [sub_mul,inv_mul_cancel_right₀ hp]
    rw [e,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.upper x)).trans
        ((h.quotient_error_le hb hx).trans (mul_le_mul_of_nonneg_right (hB x) hc))
  · rw [hb₀ x hx,direction_zero hx,zero_mul,sub_zero,abs_zero]
    exact mul_nonneg hB₀ hc

theorem haar_zero (l : List Bool) {x : ℝ} (hx : x ∉ Ioc (0 : ℝ) 1) : haar l x = 0 := by
  have h : x ∉ wordCell l := fun h => hx (wordCell_subset h)
  have h₁ := abs_haar_eq_sqrt l x
  rw [indicator_of_notMem (s := wordCell l) h,mul_zero] at h₁
  exact abs_eq_zero.mp h₁

theorem sq_haar_eq (l : List Bool) (x : ℝ) : haar l x^2 =
    2^l.length*(wordCell l).indicator 1 x := by
  rw [← sq_abs,abs_haar_eq_sqrt,mul_pow,← pow_mul,mul_comm l.length 2,pow_mul,
      Real.sq_sqrt zero_le_two]
  by_cases h : x ∈ wordCell l <;> simp [h]

/-- The direction of a Haar function has a bounded integral of the square, for a bounded density. -/
theorem Regular.square_integral_le (h : Regular m c C) {l : List Bool} (hJ : l.length+1 ≤ J)
    {f : ℝ → ℝ} (hf : Integrable f (volume.restrict (Ioc 0 1))) (hp : ∀ x, 0 ≤ f x) {M : ℝ}
      (hM : ∀ x ∈ Ioc (0 : ℝ) 1, f x ≤ M) :
    ∫ x in Ioc (0 : ℝ) 1, f x*direction J m (haar l) x^2 ≤ M*(c⁻¹)^2 := by
  have hs : IsStep J (haar l) := (haar_isStep l).mono hJ
  have i : IntegrableOn (fun x => M*(c⁻¹)^2*2^l.length*(wordCell l).indicator (1 : ℝ → ℝ) x) (Ioc 0 1) := by
    refine Integrable.const_mul ?_ _
    exact (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).indicator (measurableSet_wordCell l)
  have b : ∀ x ∈ Ioc (0 : ℝ) 1, f x*direction J m (haar l) x^2 ≤ M*(c⁻¹)^2*2^l.length*(wordCell l).indicator (1 : ℝ → ℝ) x := fun x hx => by
    have h₁ : direction J m (haar l) x^2 ≤ (abs (haar l x)*c⁻¹)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_direction_le hs x) 2
    rw [mul_pow,sq_abs,sq_haar_eq] at h₁
    refine (mul_le_mul (hM x hx) h₁ (sq_nonneg _) ((hp x).trans (hM x hx))).trans_eq ?_
    ring
  have i₀ : IntegrableOn (fun x => f x*direction J m (haar l) x^2) (Ioc 0 1) := by
    refine Integrable.mono' i ?_ ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_))
    · exact hf.aestronglyMeasurable.mul ((measurable_direction J m _).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp x) (sq_nonneg _))]
      exact b x hx
  refine (setIntegral_mono_on i₀ i measurableSet_Ioc b).trans_eq ?_
  rw [integral_const_mul,setIntegral_indicator (measurableSet_wordCell l),inter_eq_self_of_subset_right wordCell_subset]
  have h₂ : ∫ x in wordCell l, (1 : ℝ → ℝ) x = ((2 : ℝ)^l.length)⁻¹ := by
    rw [← volume_wordCell_eq l]
    simp
  rw [h₂]
  field_simp

end NonparametricBayes.HaarBias
end
