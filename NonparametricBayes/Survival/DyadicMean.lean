/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Means over dyadic cells
The cell of depth J at a point x is the half-open interval of length 2^(-J) with dyadic end points that contains x. The mean over the cell at x is a step function of x. It is the orthogonal projection onto the Haar functions of the first J levels. A multiplication by a function that is constant on the cells commutes with the means. Castillo and van der Pas, arXiv:2005.02889v3, use these projections for ψ/M₀, where ψ is a Haar function, in (11), p. 8 of the PDF.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes.DyadicMean

/-- The dyadic cell of depth J at x. -/
def cell (J : ℕ) (x : ℝ) : Set ℝ := {y | ⌈(2 : ℝ)^J*y⌉ = ⌈(2 : ℝ)^J*x⌉}

/-- The mean of a function over the dyadic cell of depth J. -/
def cellMean (J : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ := 2^J*∫ y in cell J x, g y

/-- A function that is constant on the dyadic cells of depth J. -/
def IsStep (J : ℕ) (g : ℝ → ℝ) : Prop := ∀ x y, y ∈ cell J x → g y = g x

variable {J : ℕ} {g b : ℝ → ℝ} {x : ℝ}

theorem mem_cell (J : ℕ) (x : ℝ) : x ∈ cell J x := rfl

theorem cell_congr {y : ℝ} (h : y ∈ cell J x) : cell J y = cell J x := by
  ext z
  exact ⟨fun hz => Eq.trans hz h,fun hz => Eq.trans hz (Eq.symm h)⟩

theorem cell_eq (J : ℕ) (x : ℝ) : cell J x = Ioc (((⌈(2 : ℝ)^J*x⌉ : ℝ)-1)/2^J) ((⌈(2 : ℝ)^J*x⌉ : ℝ)/2^J) := by
  have hp : (0 : ℝ) < 2^J := by positivity
  ext y
  change ⌈(2 : ℝ)^J*y⌉ = ⌈(2 : ℝ)^J*x⌉ ↔ _
  rw [Int.ceil_eq_iff,mem_Ioc,div_lt_iff₀ hp,le_div_iff₀ hp,mul_comm y]

theorem measurableSet_cell (J : ℕ) (x : ℝ) : MeasurableSet (cell J x) := by
  rw [cell_eq]
  exact measurableSet_Ioc

theorem volume_cell_eq (J : ℕ) (x : ℝ) : volume.real (cell J x) = ((2 : ℝ)^J)⁻¹ := by
  have hp : (0 : ℝ) < 2^J := by positivity
  rw [cell_eq,Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right (by linarith) hp.le)]
  field_simp
  ring

theorem volume_cell_ne_top (J : ℕ) (x : ℝ) : volume (cell J x) ≠ ⊤ := by
  rw [cell_eq]
  exact measure_Ioc_lt_top.ne

theorem dist_cell_le {y : ℝ} (h : y ∈ cell J x) : |y-x| ≤ ((2 : ℝ)^J)⁻¹ := by
  have hp : (0 : ℝ) < 2^J := by positivity
  have h₁ := h
  have h₂ := mem_cell J x
  rw [cell_eq] at h₁ h₂
  have h₃ : (⌈(2 : ℝ)^J*x⌉ : ℝ)/2^J-(⌈(2 : ℝ)^J*x⌉-1)/2^J = ((2 : ℝ)^J)⁻¹ := by field_simp; ring
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem cell_unit_le (hx : x ∈ Ioc (0 : ℝ) 1) : cell J x ⊆ Ioc 0 1 := by
  have hp : (0 : ℝ) < 2^J := by positivity
  rw [cell_eq]
  have h₁ : (1 : ℤ) ≤ ⌈(2 : ℝ)^J*x⌉ := Int.one_le_ceil_iff.mpr (mul_pos hp hx.1)
  have h₂ : ⌈(2 : ℝ)^J*x⌉ ≤ 2^J := Int.ceil_le.mpr (by push_cast; exact mul_le_of_le_one_right hp.le hx.2)
  have h₃ : (1 : ℝ) ≤ ⌈(2 : ℝ)^J*x⌉ := by exact_mod_cast h₁
  have h₄ : (⌈(2 : ℝ)^J*x⌉ : ℝ) ≤ 2^J := by exact_mod_cast h₂
  exact Ioc_subset_Ioc (div_nonneg (by linarith) hp.le) ((div_le_one hp).mpr h₄)

theorem cellMean_isStep (J : ℕ) (g : ℝ → ℝ) : IsStep J (cellMean J g) := fun x y h => by
  rw [cellMean,cellMean,cell_congr h]

theorem IsStep.measurable (h : IsStep J g) : Measurable g := by
  have hp : (0 : ℝ) < 2^J := by positivity
  have e : g = (fun k : ℤ => g (k/2^J)) ∘ fun x => ⌈(2 : ℝ)^J*x⌉ := by
    funext x
    refine (h x _ ?_).symm
    change ⌈(2 : ℝ)^J*(⌈(2 : ℝ)^J*x⌉/2^J)⌉ = ⌈(2 : ℝ)^J*x⌉
    rw [mul_div_cancel₀ _ hp.ne',Int.ceil_intCast]
  rw [e]
  exact Measurable.of_discrete.comp (Int.measurable_ceil.comp (measurable_id.const_mul _))

theorem measurable_cellMean (J : ℕ) (g : ℝ → ℝ) : Measurable (cellMean J g) := (cellMean_isStep J g).measurable

theorem cellMean_const (J : ℕ) (c x : ℝ) : cellMean J (fun _ => c) x = c := by
  have hp : (2 : ℝ)^J ≠ 0 := by positivity
  rw [cellMean,setIntegral_const,volume_cell_eq,smul_eq_mul,mul_inv_cancel_left₀ hp]

/-- The mean over a cell is close to every value in the cell if the function oscillates little in the cell. -/
theorem cellMean_sub_le (hg : IntegrableOn g (cell J x)) {c w : ℝ} (h : ∀ y ∈ cell J x, |g y-c| ≤ w) : |cellMean J g x-c| ≤ w := by
  have hp : (0 : ℝ) < 2^J := by positivity
  have e : cellMean J g x-c = 2^J*∫ y in cell J x, (g y-c) := by
    conv_lhs => rw [← cellMean_const J c x]
    rw [cellMean,cellMean,← mul_sub,integral_sub hg (integrableOn_const (volume_cell_ne_top J x))]
  rw [e,abs_mul,abs_of_pos hp]
  have h₁ : ‖∫ y in cell J x, (g y-c)‖ ≤ w*volume.real (cell J x) := norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (volume_cell_ne_top J x)) h
  rw [volume_cell_eq,Real.norm_eq_abs] at h₁
  calc 2^J*|∫ y in cell J x, (g y-c)| ≤ 2^J*(w*((2 : ℝ)^J)⁻¹) := mul_le_mul_of_nonneg_left h₁ hp.le
    _ = w := by field_simp

theorem abs_cellMean_le (hg : IntegrableOn g (cell J x)) {w : ℝ} (h : ∀ y ∈ cell J x, |g y| ≤ w) :
    |cellMean J g x| ≤ w := by
  have := cellMean_sub_le (c := 0) hg (w := w) (by simpa using h)
  simpa using this

/-- A function that is constant on the cells is a common factor. -/
theorem IsStep.cellMean_mul (h : IsStep J b) (g : ℝ → ℝ) (x : ℝ) : cellMean J (fun y => b y*g y) x = b x*cellMean J g x := by
  have e : ∫ y in cell J x, b y*g y = ∫ y in cell J x, b x*g y := setIntegral_congr_fun (measurableSet_cell J x) fun y hy => by
    simp only [h x y hy]
  rw [cellMean,cellMean,e,integral_const_mul]
  ring

theorem IsStep.cellMean_eq (h : IsStep J b) (x : ℝ) : cellMean J b x = b x := by
  have := h.cellMean_mul (fun _ => 1) x
  simpa [cellMean_const] using this

/-- The error of the projection of the product of a step function and a function with a small oscillation in the cells. -/
theorem IsStep.abs_sub_cellMean_le_abs_mul (h : IsStep J b) (hg : IntegrableOn g (cell J x)) {w : ℝ}
    (hw : ∀ y ∈ cell J x, |g y-g x| ≤ w) : |b x*g x-cellMean J (fun y => b y*g y) x| ≤
      abs (b x)*w := by
  rw [h.cellMean_mul,← mul_sub,abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (cellMean_sub_le hg hw) (abs_nonneg _)

theorem IsStep.mono {J' : ℕ} (h : IsStep J b) (hJ : J ≤ J') : IsStep J' b := by
  intro x y hy
  refine h x y ?_
  have hp : (0 : ℝ) < 2^J := by positivity
  have hk : (0 : ℝ) < 2^(J'-J) := by positivity
  have e : (2 : ℝ)^J' = 2^(J'-J)*2^J := by rw [← pow_add,Nat.sub_add_cancel hJ]
  have h₁ (z : ℝ) (k : ℤ) : (2 : ℝ)^J*z ≤ k ↔ ⌈(2 : ℝ)^J'*z⌉ ≤ 2^(J'-J)*k := by
    rw [Int.ceil_le,e,mul_assoc]
    push_cast
    exact (mul_le_mul_iff_right₀ hk).symm
  change ⌈(2 : ℝ)^J*y⌉ = ⌈(2 : ℝ)^J*x⌉
  have hy : ⌈(2 : ℝ)^J'*y⌉ = ⌈(2 : ℝ)^J'*x⌉ := hy
  refine le_antisymm (Int.ceil_le.mpr ?_) (Int.ceil_le.mpr ?_)
  · rw [h₁,hy,← h₁]
    exact Int.le_ceil _
  · rw [h₁,← hy,← h₁]
    exact Int.le_ceil _

end NonparametricBayes.DyadicMean
end
