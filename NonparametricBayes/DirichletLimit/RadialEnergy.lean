/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RadialBounds

/-! # Gaussian approximation of a Dirichlet projection
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Bounds depend only on weighted energy, maximum coefficient, and total shape.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

variable {I : Type*} [Fintype I]

def quad (α : I → ℝ≥0) (u : I → ℝ) := ∑ i, (α i : ℝ) * (u i)^2

theorem quad_nonneg (α : I → ℝ≥0) (u : I → ℝ) : 0 ≤ quad α u :=
  Finset.sum_nonneg fun i _ => by positivity

theorem abs_energy_le {α : I → ℝ≥0} {u : I → ℝ} {d : ℝ}
    (hu : ∀ i, |u i| ≤ d) (hd : d ≤ 1/2) (hz : ∑ i, (α i : ℝ)*u i = 0) :
    |energy α u - quad α u / 2| ≤ 2*d*quad α u := by
  unfold energy quad
  rw [← sub_zero (∑ i, (α i : ℝ)*cumulant (u i)),← hz,← Finset.sum_sub_distrib,
    Finset.sum_div,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, show (α i : ℝ)*u i^2/2 = (α i : ℝ)*(u i^2/2) by ring,
    ← mul_sub,abs_mul,abs_of_nonneg (α i).coe_nonneg]
  refine (mul_le_mul_of_nonneg_left (abs_cumulant_le ((hu i).trans hd))
    (α i).coe_nonneg).trans ?_
  rw [pow_succ,sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left (hu i)
    (show 0 ≤ (α i:ℝ)*u i^2 by positivity)]

theorem energy_le_quad {α : I → ℝ≥0} {u : I → ℝ} {c : ℝ}
    (hu : ∀ i, |u i| ≤ 1/6) (hc : |c| ≤ 3) (hz : ∑ i, (α i : ℝ)*u i = 0) :
    energy α (fun i => c*u i) ≤ 18*quad α u := by
  have hb (i : I) : |c*u i| ≤ 1/2 := by
    rw [abs_mul]
    nlinarith [mul_le_mul hc (hu i) (abs_nonneg _) (by norm_num)]
  have he : ∑ i, (α i : ℝ)*(c*u i) = 0 := by
    simp_rw [mul_left_comm (α _ : ℝ) c,← Finset.mul_sum,hz,mul_zero]
  have hq : quad α (fun i => c*u i) = c^2 * quad α u := by
    unfold quad
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h := (abs_le.mp (abs_energy_le hb le_rfl he)).2
  rw [hq] at h
  have hs : c^2 ≤ 9 := by nlinarith [sq_abs c,abs_nonneg c]
  nlinarith [mul_le_mul_of_nonneg_right hs (quad_nonneg α u),quad_nonneg α u]

theorem exp_gap_le {x y b : ℝ} (hx : x ≤ b) (hy : y ≤ b) :
    |exp x-exp y| ≤ |x-y| * exp b := by
  have h (u v : ℝ) (hu : u ≤ b) (h : u-v ≤ |x-y|) :
      exp u - exp v ≤ |x-y| * exp b := by
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (v-u)) (exp_pos u).le
    rw [← exp_add,sub_add_cancel] at ht
    exact (show exp u-exp v ≤ (u-v)*exp u by linarith).trans
      (mul_le_mul h (exp_le_exp.mpr hu) (exp_pos _).le (abs_nonneg _))
  exact abs_sub_le_iff.mpr ⟨h _ _ hx (le_abs_self _),h _ _ hy
    (by rw [abs_sub_comm]; exact le_abs_self _)⟩

end NonparametricBayes.LaplaceTransform
