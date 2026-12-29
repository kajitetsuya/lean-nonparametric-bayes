/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ShapeProfile
public import NonparametricBayes.PolyaTree.EmpiricalHaar

/-! # Uniform error on the retained levels
Castillo (2017), Theorem 3, p. 2081, empirical centering.
Only the monotone profile and an upper bound at the last
retained level enter the geometric summation.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
namespace NonparametricBayes

variable {P : Measure (ℕ → Bool)} {a : ℕ → ℝ≥0} {n : ℕ} {s : ℕ → ℝ}
    {b d c C H A B : ℝ}

def profileTerm (a : ℕ → ℝ≥0) (M : ℝ) (j : ℕ) :=
  √(a j:ℝ)*(M*√(j+1:ℝ))

theorem ShapeProfile.partial_sum_le (hs : ShapeProfile a d A s)
    (hd : d ∈ Ioo (0:ℝ) 1) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    d^k * (∑ j ∈ range (k+1), profileTerm a M j) ≤
      A*M/(1-d)*s k*√(k+1:ℝ) := by
  let R := A*M/(1-d)
  have hA := hs.2.1
  have hd' := sub_pos.mpr hd.2
  have hv := hd.1
  have hR : 0 ≤ R := by unfold R;positivity
  have hr : d*R + A*M = R := by
    unfold R
    field_simp
    ring
  have he (j : ℕ) :
      d^j * profileTerm a M j ≤ A*M*s j*√(j+1:ℝ) := by
    unfold profileTerm
    have hi := mul_le_mul_of_nonneg_right (hs.2.2 j).2.2.2
      (show 0 ≤ M*√(j+1:ℝ) by positivity)
    linarith
  induction k with
  | zero =>
    rw [sum_range_one]
    refine (he 0).trans ?_
    have h0 : 0 ≤ s 0 := zero_le_one.trans (hs.2.2 0).1
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show A*M ≤ R by linarith [mul_nonneg hv.le hR]) h0)
      (sqrt_nonneg _)
  | succ k ih =>
    rw [sum_range_succ,mul_add]
    have h0 : 0 ≤ s k := zero_le_one.trans (hs.2.2 k).1
    have ht : R*s k*√(k+1:ℝ) ≤ R*s (k+1)*√((k+1:ℕ)+1:ℝ) := by
      have hu := hs.1 (Nat.le_succ k)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu hR)
        (sqrt_le_sqrt (by push_cast; linarith))
        (sqrt_nonneg _) (mul_nonneg hR (h0.trans hu))
    have hm := mul_le_mul_of_nonneg_left (ih.trans ht) hv.le
    rw [← mul_assoc,← pow_succ'] at hm
    refine (add_le_add hm (he (k+1))).trans_eq ?_
    change _ = R*s (k+1)*_
    conv_rhs => rw [← hr]
    ring

def ProfileCut (d : ℝ) (s : ℕ → ℝ) (B : ℝ) (n k : ℕ) : Prop :=
  (∀ j ≤ k, (√2)^j*s j ≤ B*√(n:ℝ)*d^j) ∧
  (∀ j > k, √(n:ℝ)*d^j ≤ B*(√2)^j*s j)

variable [IsProbabilityMeasure P]

theorem CenteredSplits.abs_centeringGap_le {y : TreeData n}
    (hu : CenteredSplits P a n H (posteriorSplit a y))
    (h : ProcessRegular P a b d c C) (hs : ShapeProfile a d A s)
    (hb : 0 < b) (hbd : b ≤ d) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H) (hn : 0 < n)
    {k : ℕ} (hk : ProfileCut d s B n k) {l : List Bool} (hl : l.length ≤ k) :
    |centeringGap a k y l| ≤ 2*(A*(4*H+2*C*A)/(1-d))*B*√(l.length+1:ℝ) := by
  let M := 4*H+2*C*A
  let R := A*M/(1-d)
  have hA := hs.2.1
  have hd' := sub_pos.mpr hd.2
  have hv := hd.1
  have hM : 0 ≤ M := by unfold M;positivity
  have hR : 0 ≤ R := by unfold R;positivity
  have he := countBias_haar_le (h.positive_shape hc) y (E := profileTerm a M)
    (hu.abs_countCorrection_le_sqrt h hs hb hbd hc hC hh) l
  rw [centeringGap_eq_haarMass a y hn hl,abs_div,abs_of_nonneg (sqrt_nonneg _),
    div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < d^l.length by positivity)
  have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ d^l.length by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hs.partial_sum_le hd hM l.length)
    (show 0 ≤ 2*(√2)^l.length by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (hk.1 _ hl)
    (show 0 ≤ 2*R*√(l.length+1:ℝ) by positivity)
  change _ ≤ d^l.length * (2*R*B*√(l.length+1:ℝ)*√(n:ℝ))
  change _ ≤ _ * (R * s l.length * _) at h₂
  linarith

end NonparametricBayes
