/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ProcessScales

/-! # A deterministic multiscale bound for Haar fluctuations
Castillo (2017), (10) and Theorem 3, pp. 2080–2081. Both flows
are compared with the same shrinkage center. Its bias cancels
from the difference even for a very smooth prior.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Finset
open scoped NNReal
namespace NonparametricBayes

def haarMass (q : List Bool → ℝ) (l : List Bool) :=
  (√2)^l.length*(q (false::l)-q (true::l))

def scaleFactor (b d c C H : ℝ) :=
  let M := ∑' j, flowEnvelope b d c C H j
  2*exp (2*M)*(12*(H/√c))*exp (6*M)

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {b d c C H : ℝ} {n : ℕ} {u v q r : List Bool → ℝ}

theorem abs_shrinkSplit_le (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (n : ℕ) (ha : ∀ j, 0 < a j) (l : List Bool) :
    |shrinkSplit a n P l-1/2| ≤ |binaryTransition P l-1/2| := by
  let A := expectedShape a n P l
  have hp := expectedShape_pos ha n P l
  have hn : 0 ≤ (n:ℝ)*binaryMass P l := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have he : shrinkSplit a n P l-1/2 =
      ((n:ℝ)*binaryMass P l/A)*(binaryTransition P l-1/2) := by
    rw [shrinkSplit,((binaryFlow_binaryMass P).2 l).2.2.1]
    change _ / A - _ = _
    rw [div_mul_eq_mul_div,sub_eq_iff_eq_add,div_eq_iff (show A ≠ 0 from hp.ne'),add_mul,
      div_mul_cancel₀ _ (show A ≠ 0 from hp.ne')]
    unfold A expectedShape
    ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg hn hp.le)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hp).mpr
    (le_add_of_nonneg_left (by positivity)))

theorem CenteredSplits.abs_sub_half_le_flowEnvelope (h : CenteredSplits P a n H u)
    (hP : ProcessRegular P a b d c C) (hd : 0 < d) (hc : 0 < c) (hh : 0 < H)
    (hn : 0 < n) (ha : ∀ j, 0 < a j) (l : List Bool) :
    |u l-1/2| ≤ flowEnvelope b d c C H l.length := by
  have he :=
      (hP.branchRadius_le_splitScale hd hc hh hn ha l).trans
        (splitScale_le_prior hd hc hh n l.length)
  unfold flowEnvelope
  linarith [abs_sub_le (u l) (shrinkSplit a n P l) (1/2),h l,abs_shrinkSplit_le P n ha l,
    (hP l).2.1]

theorem CenteredSplits.sqrt_le_scaleFactor (hu : CenteredSplits P a n H u)
    (hv : CenteredSplits P a n H v) (hq : BinaryFlow q u) (hr : BinaryFlow r v)
    (hP : ProcessRegular P a b d c C) (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H)
    (hn : 0 < n) (ha : ∀ j, 0 < a j) (l : List Bool) :
    √(n:ℝ)*|2^l.length*q l-2^l.length*r l| ≤
      scaleFactor b d c C H*√(l.length+1:ℝ)*(√2)^l.length := by
  let D := flowEnvelope b d c C H
  let M := ∑' j, D j
  let e := fun j => 4*splitScale n d c H j
  have hD : ∀ i, 0 ≤ D i := flowEnvelope_nonneg hb.1 hd.1 hc hC hh
  have hsum (j : ℕ) : ∑ i ∈ range j, D i ≤ M :=
    (flowEnvelope_summable hb hd c C H).sum_le_tsum _ fun _ _ => hD _
  have he (i : ℕ) : 0 ≤ e i := mul_nonneg (by norm_num) (splitScale_nonneg hd.1 hc hh _ _)
  have he' (i : ℕ) : e i ≤ 2*D i := by
    unfold e D flowEnvelope
    have h₀ := hb.1
    linarith [splitScale_le_prior hd.1 hc hh n i,show 0 ≤ C*b^i by positivity]
  have hr' := hv.abs_sub_half_le_flowEnvelope hP hd.1 hc hh hn ha
  have hm (j : List Bool) : 2^j.length*r j ≤ exp (2*M) := by
    refine (hr.scaled_mass_le hD hr' j).trans (exp_le_exp.mpr ?_)
    rw [← Finset.mul_sum]
    linarith [hsum j.length]
  have hdiff (j : List Bool) : |u j-v j| ≤ e j.length := by
    have hv' := hv j
    rw [abs_sub_comm] at hv'
    unfold e
    linarith [abs_sub_le (u j) (shrinkSplit a n P j) (v j),hu j,
      hP.branchRadius_le_splitScale hd.1 hc hh hn ha j]
  have hM : ∑ i ∈ range l.length, 2*(D i+e i) ≤ 6*M := by
    refine (sum_le_sum (g := fun i => 6*D i) (fun i _ => by linarith [he' i])).trans ?_
    rw [← Finset.mul_sum]
    linarith [hsum l.length]
  have h₀ := hr.uniform_le hq (exp_pos _).le hm hD he hr' hdiff l
  let T := ∑ i ∈ range l.length, e i
  have h₁ : 0 ≤ T := sum_nonneg fun i _ => he i
  have h₂ : √(n:ℝ)*T ≤ 12*(H/√c)*√(l.length+1:ℝ)*(√2)^l.length :=
    splitScale_sum_le hc hh hn d _
  refine (mul_le_mul_of_nonneg_left (h₀.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hM) (by positivity))) (sqrt_nonneg _)).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*exp (2*M)*exp (6*M) by positivity)
  change √(n:ℝ)*(2*exp (2*M)*T*exp (6*M)) ≤
    2*exp (2*M)*(12*(H/√c))*exp (6*M)*√(l.length+1:ℝ)*(√2)^l.length
  linarith

end NonparametricBayes
