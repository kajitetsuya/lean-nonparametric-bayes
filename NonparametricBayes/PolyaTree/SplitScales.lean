/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CenteredSplits
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Two bounds for centered tree errors
Castillo (2017), Theorem 3, pp. 2080–2081. The prior shapes
give a summable bound, while the data give the scale for
a multiscale central limit theorem. The two exponents can differ.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal
namespace NonparametricBayes
variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b d c C H : ℝ} {n : ℕ}

def ProcessRegular (P : Measure (ℕ → Bool)) (a : ℕ → ℝ≥0) (b d c C : ℝ) : Prop :=
  ∀ l : List Bool, c ≤ binaryMass P l*2^l.length ∧
    |binaryTransition P l-1/2| ≤ C*b^l.length ∧
    c ≤ 2*(a l.length:ℝ)*(d^l.length)^2

def splitScale (n : ℕ) (d c H : ℝ) (j : ℕ) :=
  H/√c*√(j+1:ℝ)*min (d^j) ((√2)^j/√(n:ℝ))

def priorScale (d c H : ℝ) (j : ℕ) :=
  H/√c*(j+1:ℝ)*d^j

theorem priorScale_summable (hd : d ∈ Ioo (0:ℝ) 1) (c H : ℝ) :
    Summable (priorScale d c H) := by
  have h : ‖d‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos hd.1];exact hd.2
  have ht := ((summable_pow_mul_geometric_of_norm_lt_one 1 h).add
    (summable_geometric_of_norm_lt_one h)).mul_left (H/√c)
  convert ht using 1
  funext i
  simp only [priorScale,pow_one]
  ring

theorem splitScale_le_prior (hd : 0 < d) (hc : 0 < c) (hh : 0 < H) (n j : ℕ) :
    splitScale n d c H j ≤ priorScale d c H j := by
  have ht : √(j+1:ℝ) ≤ (j+1:ℝ) := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Nat.cast_nonneg (α := ℝ) j]⟩
  unfold splitScale priorScale
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity))
    (min_le_left _ _) (le_min (by positivity) (by positivity)) (by positivity)

theorem splitScale_nonneg (hd : 0 < d) (hc : 0 < c) (hh : 0 < H) (n j : ℕ) :
    0 ≤ splitScale n d c H j := by unfold splitScale;positivity

theorem splitScale_scaled_le (hc : 0 < c) (hh : 0 < H) (hn : 0 < n) (d : ℝ) (j : ℕ) :
    √(n:ℝ)*splitScale n d c H j ≤ H/√c*√(j+1:ℝ)*(√2)^j := by
  have he := mul_le_mul_of_nonneg_left (min_le_right (d^j) ((√2)^j/√(n:ℝ)))
    (by positivity : 0 ≤ H/√c*√(j+1:ℝ))
  exact (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans_eq (by field_simp)

theorem splitScale_sqrt_le {x A : ℝ} (hx : 0 ≤ x) (hA : 0 < A)
    (hc : 0 < c) (hh : 0 < H) (j : ℕ) (he : c ≤ A*x^2) :
    H*√((j+1:ℝ)/A) ≤ H/√c*√(j+1:ℝ)*x := by
  have ht : √c ≤ √A*x := by
    simpa only [sqrt_mul hA.le,sqrt_sq hx] using sqrt_le_sqrt he
  rw [sqrt_div (by positivity)]
  calc
    _ = H/√c*√(j+1:ℝ)*(√c/√A) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm])) (by positivity)

omit [IsProbabilityMeasure P] in
theorem ProcessRegular.branchRadius_le_splitScale (h : ProcessRegular P a b d c C)
    (hd : 0 < d) (hc : 0 < c) (hh : 0 < H) (hn : 0 < n)
    (ha : ∀ j, 0 < a j) (l : List Bool) :
    branchRadius P a n H l ≤ splitScale n d c H l.length := by
  let A := expectedShape a n P l
  have hA : 0 < A := expectedShape_pos ha n P l
  unfold splitScale
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · apply splitScale_sqrt_le (by positivity) hA hc hh
    refine (h l).2.2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  apply splitScale_sqrt_le (by positivity) hA hc hh
  rw [div_pow,sq_sqrt (Nat.cast_nonneg _),← pow_mul,mul_comm l.length 2,pow_mul,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold A expectedShape
  linarith [mul_le_mul_of_nonneg_right (h l).1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    show 0 ≤ 2*(a l.length:ℝ)*2^l.length by positivity]

end NonparametricBayes
