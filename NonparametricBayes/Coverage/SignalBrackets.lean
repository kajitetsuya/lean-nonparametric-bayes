/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ResidueLimit

/-! # A centered noise bracket uniform in the truth
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, proof of Theorem 3.6, pp. 19–26, and the Appendix proof of (5.4), (A.1)–(A.3), pp. 35–37. Large noncentralities are covered by two centered quadratics. This keeps the variances bounded without a norm cap on the truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

def squareCoeff (upper : Bool) (y : ℝ) :=
  if |y| ≤ 3 then (1:ℝ) else if upper then 2 else -1

def linearCoeff (y : ℝ) := if |y| ≤ 3 then 2*y else 0

def bracket (upper : Bool) (y z : ℝ) :=
  quadraticNoise (squareCoeff upper y) (linearCoeff y) 1 z

theorem sq_linearCoeff_le (upper : Bool) (y : ℝ) :
    linearCoeff y ^ 2+2*squareCoeff upper y ^ 2 ≤ 38 := by
  by_cases h : |y| ≤ 3
  · simp only [linearCoeff,squareCoeff,ite_eq_left h]
    nlinarith [(abs_le.mp h).1,(abs_le.mp h).2]
  cases upper <;> norm_num [linearCoeff,squareCoeff,h]

theorem bracket_bounds (y z : ℝ) :
    y^2/4+bracket false y z ≤ (z+y)^2-1 ∧ (z+y)^2-1 ≤ 3*y^2+bracket true y z := by
  by_cases h : |y| ≤ 3
  · simp only [bracket,quadraticNoise,squareCoeff,linearCoeff,ite_eq_left h]
    constructor <;> nlinarith [sq_nonneg y]
  have hh : 9 ≤ y^2 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (le_of_not_ge h) 2
    rw [sq_abs] at ht
    exact (show (9:ℝ) = 3^2 by norm_num).trans_le ht
  simp [bracket,quadraticNoise,squareCoeff,linearCoeff,h]
  constructor <;> nlinarith [sq_nonneg (2*z+y),sq_nonneg (z-y)]

def fluctuation (upper : Bool) (y w : Seq) (m : ℕ) (z : Seq) :=
  ∑ i ∈ Finset.range m, w i*bracket upper (y i) (z i)

theorem lintegral_standard_le_ofReal_sqrt {w : Seq} {m : ℕ} {B : ℝ} (upper : Bool) (y : Seq)
    (hw : ∑ i ∈ Finset.range m, w i^2 ≤ B) :
    (∫⁻ z, ‖fluctuation upper y w m z‖ₑ ∂WhiteNoise.standard ℕ) ≤
      ENNReal.ofReal (√(38*B)) := by
  let a := fun i => w i*squareCoeff upper (y i)
  let b := fun i => w i*linearCoeff (y i)
  have he : fluctuation upper y w m = finiteResidue a b m := by
    funext z
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [residue,a,b,bracket,quadraticNoise]
    ring
  rw [he]
  refine (lintegral_standard_le a b m).trans (ENNReal.ofReal_le_ofReal (sqrt_le_sqrt ?_))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 38))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold a b
  nlinarith only [mul_le_mul_of_nonneg_left (sq_linearCoeff_le upper (y i)) (sq_nonneg (w i))]

end NonparametricBayes.AdaptiveCredibleBall
