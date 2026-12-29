/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxPairing
public import NonparametricBayes.Survival.CenteringError
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The least favorable directions of the Cox model and their projections
Ning and Castillo, arXiv:2205.12489v3, (6), (14), and (15), pp. 8 and 12 of the PDF. A linear functional of the regression vector and of the baseline hazard rate is the LAN inner product with a direction (a,g). The vector a solves a linear equation with the efficient information matrix. The function g has the projection onto the step functions of depth J, with an error of the order 2^(-J).
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes.CoxDirection
open DyadicMean HaarDensity HaarBias HazardExpansion HazardPath CoxPairing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The conditions on the limits of the averages over the risk sets, on the unit interval. -/
structure Smooth (M : Moments V) (K c L : ℝ) : Prop extends M.Bounded K where
  one_add : ∀ u v x, M.one (u+v) x = M.one u x+M.one v x
  one_smul : ∀ (r : ℝ) v x, M.one (r • v) x = r*M.one v x
  two_comm : ∀ u v x, M.two u v x = M.two v u x
  two_add_left : ∀ u v w x, M.two (u+v) w x = M.two u w x+M.two v w x
  two_smul_left : ∀ (r : ℝ) u v x, M.two (r • u) v x = r*M.two u v x
  two_add_right : ∀ u v w x, M.two u (v+w) x = M.two u v x+M.two u w x
  two_smul_right : ∀ (r : ℝ) u v x, M.two u (r • v) x = r*M.two u v x
  bound_nonneg : 0 ≤ K
  lower_pos : 0 < c
  lower : ∀ x ∈ Ioc (0 : ℝ) 1, c ≤ M.zero x
  constant_nonneg : 0 ≤ L
  zero_lipschitz : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, |M.zero x-M.zero y| ≤ L*|x-y|
  one_lipschitz : ∀ v, ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, |M.one v x-M.one v y| ≤ L*‖v‖*|x-y|

/-- The efficient information as a bilinear form. -/
def efficient (l₀ : ℝ → ℝ) (M : Moments V) (u a : V) : ℝ := ∫ x, l₀ x*(M.two u a x-M.one u x*(M.one a x/M.zero x)) ∂unit

/-- The integral of l₀ b M₁(u)/M₀. -/
def mixed (l₀ : ℝ → ℝ) (M : Moments V) (b : ℝ → ℝ) (u : V) : ℝ := ∫ x, l₀ x*(b x*(M.one u x/M.zero x)) ∂unit

/-- The function part of the direction. -/
def slope (M : Moments V) (a : V) (b : ℝ → ℝ) (x : ℝ) : ℝ := (b x-M.one a x)/M.zero x

/-- The projection of the function part. -/
def projection (J : ℕ) (M : Moments V) (a : V) (b : ℝ → ℝ) : ℝ → ℝ := direction J M.zero fun x => b x-M.one a x

variable {M : Moments V} {K c L B : ℝ} {l₀ b k : ℝ → ℝ} {a u : V} {J : ℕ}

theorem ae_unit {p : ℝ → Prop} (h : ∀ x ∈ Ioc (0 : ℝ) 1, p x) : ∀ᵐ x ∂unit, p x := (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall h)

/-- A product of an integrable function and a function that is bounded on the unit interval. -/
theorem integrable_unit (hk : Integrable k unit) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ C) : Integrable (fun x => k x*f x) unit :=
  hk.mul_bdd (c := C) hf.aestronglyMeasurable (ae_unit hC)

theorem projection_apply {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : projection J M a b x = cellMean J (slope M a b) x := by
  rw [projection,direction,indicator_of_mem (s := Ioc (0 : ℝ) 1) hx]
  rfl

theorem measurable_projection : Measurable (projection J M a b) := measurable_direction J _ _

namespace Smooth
variable (h : Smooth M K c L)
include h

theorem inv_zero_pos_and_inv_zero_le_inv {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < (M.zero x)⁻¹ ∧
    (M.zero x)⁻¹ ≤ c⁻¹ :=
  ⟨inv_pos.mpr (h.lower_pos.trans_le (h.lower x hx)),inv_anti₀ h.lower_pos (h.lower x hx)⟩

theorem one_quotient_le (v : V) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : |M.one v x/M.zero x| ≤
    K*‖v‖*c⁻¹ := by
  rw [div_eq_mul_inv,abs_mul,abs_of_pos (h.inv_zero_pos_and_inv_zero_le_inv hx).1]
  exact mul_le_mul (h.one_le v x) (h.inv_zero_pos_and_inv_zero_le_inv hx).2
      (h.inv_zero_pos_and_inv_zero_le_inv hx).1.le (mul_nonneg h.bound_nonneg (norm_nonneg v))

theorem measurable_quotient (v : V) : Measurable fun x => M.one v x/M.zero x := (h.one_measurable v).div h.zero_measurable

theorem measurable_slope (hb : Measurable b) (a : V) : Measurable (slope M a b) := (hb.sub (h.one_measurable a)).div h.zero_measurable

theorem slope_le {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : |slope M a b x| ≤ (|b x|+K*‖a‖)*c⁻¹ := by
  rw [slope,div_eq_mul_inv,abs_mul,abs_of_pos (h.inv_zero_pos_and_inv_zero_le_inv hx).1]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (h.one_le a x)))
      (h.inv_zero_pos_and_inv_zero_le_inv hx).2 (h.inv_zero_pos_and_inv_zero_le_inv hx).1.le
        (add_nonneg (abs_nonneg _) (mul_nonneg h.bound_nonneg (norm_nonneg a)))

/-- The change of the function part on a cell where b is constant. -/
theorem slope_lipschitz_le {x y : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Ioc (0 : ℝ) 1)
    (hb : b y = b x) : |slope M a b y-slope M a b x| ≤ ((|b x|+K*‖a‖)*(L/c^2)+L*‖a‖*c⁻¹)*|y-x| := by
  have px := h.lower_pos.trans_le (h.lower x hx)
  have py := h.lower_pos.trans_le (h.lower y hy)
  have hc := h.lower_pos
  have e : slope M a b y-slope M a b x = (b x-M.one a x)*((M.zero x-M.zero y)*((M.zero y)⁻¹*(M.zero x)⁻¹))+(M.one a x-M.one a y)*(M.zero y)⁻¹ := by
    rw [slope,slope,hb]
    field_simp
    ring
  have h₁ : (M.zero y)⁻¹*(M.zero x)⁻¹ ≤ (c^2)⁻¹ := by
    rw [sq,mul_inv]
    exact mul_le_mul (h.inv_zero_pos_and_inv_zero_le_inv hy).2
        (h.inv_zero_pos_and_inv_zero_le_inv hx).2 (inv_pos.mpr px).le (inv_pos.mpr hc).le
  have h₂ : |(M.zero x-M.zero y)*((M.zero y)⁻¹*(M.zero x)⁻¹)| ≤ L*abs (x-y)*(c^2)⁻¹ := by
    rw [abs_mul,abs_of_pos (mul_pos (inv_pos.mpr py) (inv_pos.mpr px))]
    exact mul_le_mul (h.zero_lipschitz x hx y hy) h₁ (mul_pos (inv_pos.mpr py) (inv_pos.mpr px)).le (mul_nonneg h.constant_nonneg (abs_nonneg _))
  have h₃ : |b x-M.one a x| ≤ |b x|+K*‖a‖ := (abs_sub _ _).trans (add_le_add le_rfl (h.one_le a x))
  have h₄ : 0 ≤ |b x|+K*‖a‖ := add_nonneg (abs_nonneg _) (mul_nonneg h.bound_nonneg (norm_nonneg a))
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (b := (|b x|+K*‖a‖)*(L*abs (x-y)*(c^2)⁻¹)) (d := L*‖a‖*abs (x-y)*c⁻¹) ?_ ?_).trans (le_of_eq ?_))
  · rw [abs_mul]
    exact mul_le_mul h₃ h₂ (abs_nonneg _) h₄
  · rw [abs_mul,abs_of_pos (inv_pos.mpr py)]
    exact mul_le_mul (h.one_lipschitz a x hx y hy) (h.inv_zero_pos_and_inv_zero_le_inv hy).2
        (inv_pos.mpr py).le
          (mul_nonneg (mul_nonneg h.constant_nonneg (norm_nonneg a)) (abs_nonneg _))
  · rw [abs_sub_comm x y]
    ring

/-- The slope of a step function is integrable on the cells. -/
theorem integrableOn_slope (hb : IsStep J b) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (slope M a b) (cell J x) := by
  refine Measure.integrableOn_of_bounded (volume_cell_ne_top J x) (h.measurable_slope hb.measurable a).aestronglyMeasurable (M := (|b x|+K*‖a‖)*c⁻¹) ?_
  refine (ae_restrict_iff' (measurableSet_cell J x)).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  have := h.slope_le (a := a) (b := b) (cell_unit_le hx hy)
  rwa [hb x y hy] at this

/-- The projection error. -/
theorem projection_error_le (hb : IsStep J b) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    |projection J M a b x-slope M a b x| ≤ ((|b x|+K*‖a‖)*(L/c^2)+L*‖a‖*c⁻¹)*((2 : ℝ)^J)⁻¹ := by
  rw [projection_apply hx]
  have hC : 0 ≤ (|b x|+K*‖a‖)*(L/c^2)+L*‖a‖*c⁻¹ := by
    have := h.bound_nonneg
    have := h.constant_nonneg
    have := h.lower_pos
    positivity
  refine cellMean_sub_le (h.integrableOn_slope hb hx) fun y hy =>
      (h.slope_lipschitz_le hx (cell_unit_le hx hy) (hb x y hy)).trans
        (mul_le_mul_of_nonneg_left (dist_cell_le hy) hC)

theorem projection_abs_le (hb : IsStep J b) (x : ℝ) : |projection J M a b x| ≤
    (|b x|+K*‖a‖)*c⁻¹ := by
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [projection_apply hx]
    refine abs_cellMean_le (h.integrableOn_slope hb hx) fun y hy => ?_
    have := h.slope_le (a := a) (b := b) (cell_unit_le hx hy)
    rwa [hb x y hy] at this
  · rw [projection,direction_zero hx,abs_zero]
    exact mul_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg h.bound_nonneg (norm_nonneg a))) (inv_pos.mpr h.lower_pos).le

/-- The LAN inner product with the least favorable direction. -/
theorem pairing_eq (hl₀ : Integrable l₀ unit) (hb : Measurable b) (hB : ∀ x, |b x| ≤ B) :
    pairing unit l₀ M u k a (slope M a b) = ∫ x, k x*b x ∂unit+(efficient l₀ M u a+mixed l₀ M b u) := by
  have i₁ : Integrable (fun x => l₀ x*(M.two u a x-M.one u x*(M.one a x/M.zero x))) unit := integrable_unit hl₀ ((h.two_measurable u a).sub ((h.one_measurable u).mul (h.measurable_quotient a))) (C := K*(‖u‖*‖a‖)+K*‖u‖*(K*‖a‖*c⁻¹)) fun x hx => by
    refine (abs_sub _ _).trans (add_le_add (h.two_le u a x) ?_)
    rw [abs_mul]
    exact mul_le_mul (h.one_le u x) (h.one_quotient_le a hx) (abs_nonneg _)
        (mul_nonneg h.bound_nonneg (norm_nonneg u))
  have i₂ : Integrable (fun x => l₀ x*(b x*(M.one u x/M.zero x))) unit := integrable_unit hl₀ (hb.mul (h.measurable_quotient u)) (C := B*(K*‖u‖*c⁻¹)) fun x hx => by
    rw [abs_mul]
    exact mul_le_mul (hB x) (h.one_quotient_le u hx) (abs_nonneg _) ((abs_nonneg _).trans (hB x))
  rw [pairing,efficient,mixed,← integral_add i₁ i₂]
  congr 1
  · refine integral_congr_ae (ae_unit fun x hx => ?_)
    have hp : M.zero x ≠ 0 := (h.lower_pos.trans_le (h.lower x hx)).ne'
    change k x*(M.one a x+(b x-M.one a x)/M.zero x*M.zero x) = k x*b x
    rw [div_mul_cancel₀ _ hp]
    ring
  · refine integral_congr_ae (ae_unit fun x _ => ?_)
    change l₀ x*(M.two u a x+(b x-M.one a x)/M.zero x*M.one u x) = l₀ x*(M.two u a x-M.one u x*(M.one a x/M.zero x))+l₀ x*(b x*(M.one u x/M.zero x))
    ring

/-- The LAN inner products with two functions that are uniformly close. -/
theorem abs_pairing_le (hk : Integrable k unit) (hl₀ : Integrable l₀ unit) (hp₀ : ∀ x, 0 ≤ l₀ x)
    {g g' : ℝ → ℝ} (hg : Measurable g) (hg' : Measurable g') {G E : ℝ}
      (hG : ∀ x ∈ Ioc (0 : ℝ) 1, |g x| ≤ G) (hG' : ∀ x ∈ Ioc (0 : ℝ) 1, |g' x| ≤ G)
        (hE : ∀ x ∈ Ioc (0 : ℝ) 1, |g x-g' x| ≤ E) :
    |pairing unit l₀ M u k a g-pairing unit l₀ M u k a g'| ≤ E*K*(∫ x, |k x| ∂unit+‖u‖*∫ x, l₀ x ∂unit) := by
  have hK := h.bound_nonneg
  have hG₀ : 0 ≤ G := (abs_nonneg _).trans (hG 1 ⟨one_pos,le_rfl⟩)
  have hE₀ : 0 ≤ E := (abs_nonneg _).trans (hE 1 ⟨one_pos,le_rfl⟩)
  have i₁ {f : ℝ → ℝ} (hf : Measurable f) (hF : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ G) : Integrable (fun x => k x*(M.one a x+f x*M.zero x)) unit := integrable_unit hk ((h.one_measurable a).add (hf.mul h.zero_measurable)) (C := K*‖a‖+G*K) fun x hx => by
    refine (abs_add_le _ _).trans (add_le_add (h.one_le a x) ?_)
    rw [abs_mul]
    exact mul_le_mul (hF x hx) (h.zero_le x) (abs_nonneg _) hG₀
  have i₂ {f : ℝ → ℝ} (hf : Measurable f) (hF : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ G) : Integrable (fun x => l₀ x*(M.two u a x+f x*M.one u x)) unit := integrable_unit hl₀ ((h.two_measurable u a).add (hf.mul (h.one_measurable u))) (C := K*(‖u‖*‖a‖)+G*(K*‖u‖)) fun x hx => by
    refine (abs_add_le _ _).trans (add_le_add (h.two_le u a x) ?_)
    rw [abs_mul]
    exact mul_le_mul (hF x hx) (h.one_le u x) (abs_nonneg _) hG₀
  have e₁ : |∫ x, k x*(M.one a x+g x*M.zero x) ∂unit-∫ x, k x*(M.one a x+g' x*M.zero x) ∂unit| ≤ E*K*∫ x, |k x| ∂unit := by
    rw [← integral_sub (i₁ hg hG) (i₁ hg' hG'),← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun x => k x*(M.one a x+g x*M.zero x)-k x*(M.one a x+g' x*M.zero x)) (hk.abs.const_mul _) (ae_unit fun x hx => ?_)
    rw [show k x*(M.one a x+g x*M.zero x)-k x*(M.one a x+g' x*M.zero x) = (g x-g' x)*M.zero x*k x by ring,Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hE x hx) (h.zero_le x) (abs_nonneg _) hE₀) (abs_nonneg _)
  have e₂ : |∫ x, l₀ x*(M.two u a x+g x*M.one u x) ∂unit-∫ x, l₀ x*(M.two u a x+g' x*M.one u x) ∂unit| ≤ E*(K*‖u‖)*∫ x, l₀ x ∂unit := by
    rw [← integral_sub (i₂ hg hG) (i₂ hg' hG'),← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun x => l₀ x*(M.two u a x+g x*M.one u x)-l₀ x*(M.two u a x+g' x*M.one u x)) (hl₀.const_mul _) (ae_unit fun x hx => ?_)
    rw [show l₀ x*(M.two u a x+g x*M.one u x)-l₀ x*(M.two u a x+g' x*M.one u x) = (g x-g' x)*M.one u x*l₀ x by ring,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hp₀ x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hE x hx) (h.one_le u x) (abs_nonneg _) hE₀) (hp₀ x)
  rw [pairing,pairing,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add e₁ e₂).trans (le_of_eq ?_))
  ring

/-- The error of the functional with the projected direction. -/
theorem projection_pairing_le (hk : Integrable k unit) (hl₀ : Integrable l₀ unit)
    (hp₀ : ∀ x, 0 ≤ l₀ x) (hb : IsStep J b) (hB : ∀ x, |b x| ≤ B) :
    |∫ x, k x*b x ∂unit+(efficient l₀ M u a+mixed l₀ M b u)-pairing unit l₀ M u k a (projection J M a b)| ≤ ((B+K*‖a‖)*(L/c^2)+L*‖a‖*c⁻¹)*((2 : ℝ)^J)⁻¹*K*(∫ x, |k x| ∂unit+‖u‖*∫ x, l₀ x ∂unit) := by
  have hK := h.bound_nonneg
  have hL := h.constant_nonneg
  have hc := h.lower_pos
  rw [← h.pairing_eq hl₀ hb.measurable hB]
  refine h.abs_pairing_le hk hl₀ hp₀ (h.measurable_slope hb.measurable a) measurable_projection
      (G := (B+K*‖a‖)*c⁻¹) (fun x hx => (h.slope_le hx).trans ?_)
        (fun x _ => (h.projection_abs_le hb x).trans ?_) fun x hx => ?_
  · have := hB x
    gcongr
  · have := hB x
    gcongr
  · rw [abs_sub_comm]
    refine (h.projection_error_le hb hx).trans ?_
    have := hB x
    gcongr

end Smooth

/-- The equation for the vector part of the direction has a solution, with a bound. -/
theorem exists_efficient_eq [FiniteDimensional ℝ V] (h : Smooth M K c L) (hl₀ : Integrable l₀ unit)
    {κ : ℝ} (hκ : 0 < κ) (hI : ∀ a, κ*‖a‖^2 ≤ efficient l₀ M a a) (f : V →ₗ[ℝ] ℝ) : ∃ a, ∀ u,
      efficient l₀ M u a = f u := by
  have i (u a : V) : Integrable (fun x => l₀ x*(M.two u a x-M.one u x*(M.one a x/M.zero x))) unit := integrable_unit hl₀ ((h.two_measurable u a).sub ((h.one_measurable u).mul (h.measurable_quotient a))) (C := K*(‖u‖*‖a‖)+K*‖u‖*(K*‖a‖*c⁻¹)) fun x hx => by
    refine (abs_sub _ _).trans (add_le_add (h.two_le u a x) ?_)
    rw [abs_mul]
    exact mul_le_mul (h.one_le u x) (h.one_quotient_le a hx) (abs_nonneg _)
        (mul_nonneg h.bound_nonneg (norm_nonneg u))
  have a₁ (u v a : V) : efficient l₀ M (u+v) a = efficient l₀ M u a+efficient l₀ M v a := by
    rw [efficient,efficient,efficient,← integral_add (i u a) (i v a)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change l₀ x*(M.two (u+v) a x-M.one (u+v) x*(M.one a x/M.zero x)) = l₀ x*(M.two u a x-M.one u x*(M.one a x/M.zero x))+l₀ x*(M.two v a x-M.one v x*(M.one a x/M.zero x))
    rw [h.two_add_left,h.one_add]
    ring
  have a₂ (r : ℝ) (u a : V) : efficient l₀ M (r • u) a = r*efficient l₀ M u a := by
    rw [efficient,efficient,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change l₀ x*(M.two (r • u) a x-M.one (r • u) x*(M.one a x/M.zero x)) = r*(l₀ x*(M.two u a x-M.one u x*(M.one a x/M.zero x)))
    rw [h.two_smul_left,h.one_smul]
    ring
  have a₃ (u v a : V) : efficient l₀ M a (u+v) = efficient l₀ M a u+efficient l₀ M a v := by
    rw [efficient,efficient,efficient,← integral_add (i a u) (i a v)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change l₀ x*(M.two a (u+v) x-M.one a x*(M.one (u+v) x/M.zero x)) = l₀ x*(M.two a u x-M.one a x*(M.one u x/M.zero x))+l₀ x*(M.two a v x-M.one a x*(M.one v x/M.zero x))
    rw [h.two_add_right,h.one_add]
    ring
  have a₄ (r : ℝ) (u a : V) : efficient l₀ M a (r • u) = r*efficient l₀ M a u := by
    rw [efficient,efficient,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change l₀ x*(M.two a (r • u) x-M.one a x*(M.one (r • u) x/M.zero x)) = r*(l₀ x*(M.two a u x-M.one a x*(M.one u x/M.zero x)))
    rw [h.two_smul_right,h.one_smul]
    ring
  let T : V →ₗ[ℝ] Module.Dual ℝ V := LinearMap.mk₂ ℝ (fun a u => efficient l₀ M u a) (fun u v a => a₃ u v a) (fun r u a => a₄ r u a) (fun a u v => a₁ u v a) fun r a u => a₂ r u a
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun a ha => ?_
    have h₁ : efficient l₀ M a a = 0 := by
      have := LinearMap.congr_fun ha a
      exact this
    have h₂ := hI a
    rw [h₁] at h₂
    have h₃ : ‖a‖^2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₃)
  have hS : Function.Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm).mp hT
  obtain ⟨a,ha⟩ := hS f
  exact ⟨a,fun u => LinearMap.congr_fun ha u⟩

/-- The bound for the vector part. -/
theorem vector_le {κ : ℝ} (hκ : 0 < κ) (hI : ∀ a, κ*‖a‖^2 ≤ efficient l₀ M a a) {C : ℝ}
    (ha : efficient l₀ M a a ≤ C*‖a‖) (hC : 0 ≤ C) : ‖a‖ ≤ C/κ := by
  rw [le_div_iff₀ hκ]
  rcases (norm_nonneg a).eq_or_lt with h₀ | h₀
  · rw [← h₀,zero_mul]
    exact hC
  · have h₁ := (hI a).trans ha
    have h₂ : ‖a‖*κ*‖a‖ ≤ C*‖a‖ := by linarith
    exact le_of_mul_le_mul_right h₂ h₀

end NonparametricBayes.CoxDirection
end
