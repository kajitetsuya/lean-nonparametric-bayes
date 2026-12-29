/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ResidueLimit

/-! # Ordered convergence after a square-summable mean shift
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equation (A.1), p. 35. Center the square at one and keep the deterministic signal in a separate absolutely summable series.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise

variable {a u : Seq}

theorem coefficient_le (ha : Summable fun i => a i^2) (i : ℕ) :
    |a i| ≤ √(∑' j, a j^2) := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  exact ha.le_tsum i (fun _ _ => sq_nonneg _)

theorem summable_sq (ha : Summable fun i => a i^2)
    (hu : Summable fun i => u i^2) : Summable fun i => a i*u i^2 := by
  refine (hu.mul_left (√(∑' j, a j^2))).of_norm_bounded fun i => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (u i))]
  exact mul_le_mul_of_nonneg_right (coefficient_le ha i) (sq_nonneg _)

theorem summable_sq_mul_sq (ha : Summable fun i => a i^2)
    (hu : Summable fun i => u i^2) : Summable fun i => a i^2*u i^2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => mul_le_mul_of_nonneg_right
    (ha.le_tsum i (fun _ _ => sq_nonneg _)) (sq_nonneg _)) (hu.mul_left _)

theorem ae_exists_sumsTo_sq_add_sub_one (ha : Summable fun i => a i^2)
    (hu : Summable fun i => u i^2) :
    ∀ᵐ z ∂standard ℕ, ∃ b, sumsTo (fun i => a i*((z i+u i)^2-1)) b := by
  let d := fun i => 2*a i*u i
  have hd : Summable fun i => d i^2+2*a i^2 := by
    refine (((summable_sq_mul_sq ha hu).mul_left 4).add (ha.mul_left 2)).congr fun i => ?_
    unfold d;ring
  filter_upwards [ae_exists_sumsTo_residue (a := a) (b := d) hd] with z hz
  obtain ⟨b,hb⟩ := hz
  have he : (fun i => a i*((z i+u i)^2-1)) =
      fun i => residue a d i z + a i*u i^2 := by
    funext i
    unfold residue d quadraticNoise
    ring
  rw [he]
  have ht := sumsTo_tsum (summable_sq ha hu)
  refine ⟨b + ∑' i, a i*u i^2,?_⟩
  unfold sumsTo prefixSum at hb ht ⊢
  simp_rw [Finset.sum_add_distrib]
  exact hb.add ht

theorem ae_summable_sq_mul_one (ha : Summable fun i => a i^2)
    (hu : Summable fun i => u i^2) :
    ∀ᵐ z ∂standard ℕ, Summable fun i => a i^2*(1+2*(z i+u i)^2) := by
  let w := fun i => squared (a i)
  have hh : Summable fun i => (w i:ℝ) := ha
  filter_upwards [ae_finiteEnergy_standard w hh] with z hz
  have ht : Summable fun i => a i^2*z i^2 := hz
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
    (ha.add ((ht.add (summable_sq_mul_sq ha hu)).mul_left 4))
  nlinarith only [mul_nonneg (sq_nonneg (a i)) (sq_nonneg (z i-u i))]

end NonparametricBayes.AdaptiveCredibleBall
