/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BiasEnvelope
public import NonparametricBayes.Series.SobolevContraction

/-! # Sobolev coefficients at the critical bias threshold
GV (2017), Theorem 12.17(i), pp. 386–387. The endpoint is pointwise for each fixed pair of sequences. Frequencies start at one.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

/-- The coefficients `c` have finite Sobolev energy of order `q`. -/
def regular (q : ℝ) (c : ℕ → ℝ) := Summable fun i => frequencyWeight q i*c i^2

/-- The prior variances `(i + 1) ^ (-2 * r)`. -/
def powerPrior (r : ℝ) (i : ℕ) : ℝ≥0 := ⟨((i:ℝ)+1)^(-2*r),by positivity⟩

theorem power_pos (r : ℝ) (i : ℕ) : 0 < powerPrior r i :=
  show (0:ℝ) < ((i:ℝ)+1)^(-2*r) by positivity

theorem powerPrior_le_one {r : ℝ} (hr : 0 ≤ r) (i : ℕ) : (powerPrior r i:ℝ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)

variable {q β r : ℝ} {c t : ℕ → ℝ}

theorem summable_regular_square (hq : 0 ≤ q) (hc : regular q c) : Summable fun i => c i^2 := by
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) hc
  exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow (by simp) (by positivity))

theorem controlled_powerPrior (hc : regular q c) (ht : regular β t) (hr : r ≤ q+β) :
    controlled c t (powerPrior r) := by
  unfold regular at hc ht
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hc.add ht)
  let x := (i:ℝ)+1
  have hx : 0 < x := by unfold x;positivity
  have hx' : 1 ≤ x := by unfold x;simp
  have ha (s : ℝ) : frequencyWeight s i = (x^s)^2 := by
    unfold frequencyWeight x
    rw [← rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  have he : √(powerPrior r i:ℝ) = (x^r)⁻¹ := by
    change √(x^(-2*r)) = _
    rw [sqrt_eq_rpow,← rpow_mul hx.le,← rpow_neg hx.le]
    congr 1
    ring
  rw [he,div_inv_eq_mul,ha,ha]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx' hr)
    (abs_nonneg (c i*t i))).trans ?_
  rw [rpow_add hx,abs_mul]
  nlinarith only [sq_nonneg (x^q*|c i|-x^β*|t i|),sq_nonneg (x^q*|c i|+x^β*|t i|),
    congrArg (fun a => (x^q)^2*a) (sq_abs (c i)),
    congrArg (fun a => (x^β)^2*a) (sq_abs (t i))]

theorem square_product (hc : Summable fun i => c i^2) (ht : Summable fun i => t i^2) :
    Summable fun i => c i*t i := by
  refine (hc.add ht).of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg (c i+t i),sq_nonneg (c i-t i)]

theorem sobolev_functional_bernstein_von_mises (hq : 0 ≤ q) (hβ : 0 ≤ β) (hr : 0 ≤ r) (h : r ≤ q+β)
    (hc : regular q c) (ht : regular β t) :
    compatible c (powerPrior r) ∧ (∀ σ, admissible c (powerPrior r) σ t) ∧
    Tendsto (fun n => gap c (powerPrior r) (noise n) t) atTop (𝓝 0) := by
  have hl := summable_regular_square hq hc
  have hd := definedAt_defined_of_summable (square_product hl (summable_regular_square hβ ht))
  have hu := controlled_powerPrior hc ht h
  refine ⟨?_,controlled_admissible (power_pos r) hd hu,
    tendsto_controlled_gap (power_pos r) hl hu tendsto_noise⟩
  exact Summable.of_nonneg_of_le (fun i => by positivity) (fun i =>
    mul_le_of_le_one_right (sq_nonneg _) (powerPrior_le_one hr i)) hl

end NonparametricBayes.WhiteNoise
