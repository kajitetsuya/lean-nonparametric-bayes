/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.GaussianShiftRatio
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # A nonlinear Gaussian experiment with a convex loss
Han, arXiv:1704.07513v3, Assumption A, Theorem 2.3, PDF pp. 5–8.
The sample has an extra coordinate measuring the difference between
the scalar signal and the length of the observed block.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

abbrev Signal := ℝ × (ℕ → ℝ)
abbrev Row (N : ℕ) := Option (Fin N) → ℝ

def block (N : ℕ) : Signal →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun f := WithLp.toLp 2 (fun i : Fin N => f.2 (N+i.val))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The distance between two signals in the first coordinate plus the Euclidean distance of their
moving blocks. -/
def loss (N : ℕ) (f g : Signal) := |f.1-g.1| + ‖block N f-block N g‖

def shift (N : ℕ) (n : ℝ) (f : Signal) : Row N :=
  fun i => √n * i.elim (f.1-‖block N f‖) (fun j => block N f j)

/-- The law of the observation in row `N` at precision `n`: independent unit normal variables with
mean `shift N n f`. -/
def sample (N : ℕ) (n : ℝ) (f : Signal) := shiftLaw (shift N n f)

variable {N : ℕ} {n : ℝ}

theorem block_continuous (N : ℕ) : Continuous (block N) := by
  change Continuous (fun f : Signal => WithLp.toLp 2 (fun i : Fin N => f.2 (N+i.val)))
  fun_prop

theorem shift_continuous (N : ℕ) (n : ℝ) : Continuous (shift N n) := by
  have h := block_continuous N
  apply continuous_pi
  intro i
  cases i <;> simp only [shift,Option.elim] <;> fun_prop

theorem withDensity_shiftLaw_eq_sample (N : ℕ) (n : ℝ) (f : Signal) :
    (shiftLaw 0).withDensity (fun x => ENNReal.ofReal (exp (shiftScore (shift N n f) x))) =
      sample N n f := shift_reference_eq _

theorem score_measurable (N : ℕ) (n : ℝ) :
    Measurable (fun p : Row N × Signal => shiftScore (shift N n p.2) p.1) := by
  have h := (shift_continuous N n).measurable
  unfold shiftScore
  fun_prop

theorem loss_continuous (N : ℕ) :
    Continuous (fun p : Signal × Signal => loss N p.1 p.2) := by
  have h := block_continuous N
  unfold loss
  fun_prop

theorem loss_self (N : ℕ) (f : Signal) : loss N f f = 0 := by simp [loss]

theorem loss_nonneg (N : ℕ) (f g : Signal) : 0 ≤ loss N f g := by unfold loss;positivity

theorem loss_symm (N : ℕ) (f g : Signal) : loss N f g = loss N g f := by
  rw [loss,loss,abs_sub_comm,norm_sub_rev]

theorem loss_triangle (N : ℕ) (f g k : Signal) :
    loss N f k ≤ loss N f g + loss N g k := by
  unfold loss
  linarith [abs_sub_le f.1 g.1 k.1,show ‖block N f - block N k‖ ≤ ‖block N f - block N g‖ + ‖block N g - block N k‖ by
    simpa only [dist_eq_norm] using dist_triangle (block N f) (block N g) (block N k)]

theorem loss_convex_le (N : ℕ) (f g k : Signal) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : a+b = 1) :
    loss N (a • f + b • g) k ≤ a*loss N f k + b*loss N g k := by
  have aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y z : E) :
      ‖a • x + b • y - z‖ ≤ a*‖x-z‖ + b*‖y-z‖ := by
    have h : a • x + b • y - z = a • (x-z) + b • (y-z) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
    rw [h]
    exact (norm_add_le _ _).trans (by rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have hh := aux f.1 g.1 k.1
  simp only [Real.norm_eq_abs] at hh
  simp only [loss,Prod.fst_add,Prod.smul_fst,map_add,map_smul]
  linarith [aux (block N f) (block N g) (block N k)]

theorem designSum_eq (hn : 0 ≤ n) (N : ℕ) (f g : Signal) :
    designSum (shift N n g) (shift N n f) =
      n * (((f.1-g.1)-(‖block N f‖-‖block N g‖))^2 + ‖block N f-block N g‖^2) := by
  unfold designSum
  rw [Fintype.sum_option,EuclideanSpace.real_norm_sq_eq,mul_add,Finset.mul_sum]
  congr 1
  · simp only [shift,Option.elim,← mul_sub,mul_pow,sq_sqrt hn]
    ring
  exact Finset.sum_congr rfl fun i _ => by
    simp [shift,← mul_sub,mul_pow,sq_sqrt hn]

theorem distortion_bounds (hn : 0 ≤ n) (N : ℕ) (f g : Signal) :
    n*(loss N f g)^2 ≤ 5*designSum (shift N n g) (shift N n f) ∧
    designSum (shift N n g) (shift N n f) ≤ 2*n*(loss N f g)^2 := by
  rw [designSum_eq hn]
  let u := f.1-g.1
  let v := ‖block N f‖-‖block N g‖
  let d := ‖block N f-block N g‖
  have hd : 0 ≤ d := norm_nonneg _
  have hv : |v| ≤ d := abs_norm_sub_norm_le _ _
  have h₁ : |u|+d ≤ |u-v|+2*d := by linarith [abs_sub_abs_le_abs_sub u v]
  have h₂ : |u-v| ≤ |u|+d := by linarith [abs_sub u v]
  change n*(|u|+d)^2 ≤ 5*(n*((u-v)^2+d^2)) ∧ n*((u-v)^2+d^2) ≤ 2*n*(|u|+d)^2
  constructor
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hn
    nlinarith [pow_le_pow_left₀ (by positivity) h₁ 2,sq_nonneg (2*|u-v|-d),sq_abs (u-v)]
  rw [mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) h₂ 2,sq_abs (u-v),mul_nonneg (abs_nonneg u) hd]

end NonparametricBayes.LatticeCounterexample
