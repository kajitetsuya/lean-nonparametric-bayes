/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.LeafApproximation

/-! # Anisotropic approximation on the actual terminal cells
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1, PDF p. 21. The selected exponents and split
counts can vary with the fitted piece. The bound requires the
terminal width estimate where the approximant is evaluated.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

variable {X L R I : Type*} [Fintype I] [Nonempty I] {leaf : X → L} {G : Set X}

def widthCost (H C : ℝ) (d : ℕ) (t : ℝ) :=
  H * (d * (2*C*(2:ℝ)^(-t)))

theorem tree_oscillation (a : R → I → ℝ) (m : R → I → ℕ) (region : X → R)
    (coord : I → X → ℝ) (f : X → ℝ)
    (hregion : ∀ x ∈ G, ∀ y ∈ G, leaf x = leaf y → region x = region y)
    {H C t : ℝ} {N : ℕ} (hH : 0 ≤ H) (hc : 1 ≤ C)
    (ha : ∀ r i, a r i ∈ Ioc (0:ℝ) 1)
    (hm : ∀ r, Counts (a r) N (m r)) (ht : ∀ r, t ≤ bandwidth (a r) N)
    (hf : ∀ x ∈ G, ∀ y ∈ G, region x = region y →
      |f x-f y| ≤ H * ∑ i, |coord i x - coord i y| ^ (a (region x) i))
    (hw : ∀ x ∈ G, ∀ y ∈ G, leaf x = leaf y → ∀ i,
      |coord i x - coord i y| ≤ C*(2:ℝ)^(-(m (region x) i:ℝ))) :
    Oscillation leaf G f (widthCost H C (Fintype.card I) t) := by
  intro x hx y hy he
  refine (hf x hx y hy (hregion x hx y hy he)).trans (mul_le_mul_of_nonneg_left
    (((hm (region x)).diameter_le (ha _) hc (fun _ => abs_nonneg _) (hw x hx y hy he)).trans ?_) hH)
  have hC := zero_lt_one.trans_le hc
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (neg_le_neg (ht _)))
    (by positivity)) (Nat.cast_nonneg _)

/-- The value `x` truncated to `[a, b]`. -/
def clamp (a b x : ℝ) := max a (min x b)

theorem clamp_contraction (a b x y : ℝ) : |clamp a b x-clamp a b y| ≤ |x-y| := by
  unfold clamp
  rw [abs_le]
  have h₁ := le_abs_self (x-y)
  have h₂ := neg_le_abs (x-y)
  have h₃ := abs_nonneg (x-y)
  grind

theorem abs_clamp_sub_le {a b x c : ℝ} (ha : a ≤ b) (hc : 0 ≤ c)
    (hl : a-c ≤ x) (hu : x ≤ b+c) : |x-clamp a b x| ≤ c := by
  unfold clamp
  rw [abs_le]
  grind

theorem power_clip_le {a b x y : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hh : x ≤ y) : x^b ≤ y^a :=
  (rpow_le_rpow_of_exponent_ge' hx (hh.trans hy) ha.le hb).trans (rpow_le_rpow hx hh ha.le)

omit [Nonempty I] in
theorem crossing_cost_le {f : (I → ℝ) → ℝ} (S : Finset I) (x y : I → ℝ)
    {a : I → ℝ} {m c H : ℝ} (hm : 0 < m) (ha : ∀ i, m ≤ a i) (hc : c ≤ 1)
    (hH : 0 ≤ H) (hx : ∀ i, |x i-y i| ≤ c) (he : ∀ i ∉ S, x i = y i)
    (hf : |f x-f y| ≤ H * ∑ i, |x i-y i| ^ (a i)) :
    |f x-f y| ≤ H * (S.card * c^m) := by
  refine hf.trans (mul_le_mul_of_nonneg_left ?_ hH)
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
    rw [he _ hi,sub_self,abs_zero,zero_rpow (hm.trans_le (ha i)).ne'])]
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := S) (fun i _ =>
    power_clip_le hm (ha i) (abs_nonneg _) hc (hx i))

end NonparametricBayes.RegressionTree
