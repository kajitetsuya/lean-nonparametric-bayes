/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.BinaryFlow
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # From split discrepancy to level variation
GV (2017), Theorem 7.16, pp. 175–176. The level distance
uses the full sum of absolute differences. Both directions of
support mismatch are allowed.
-/
@[expose] public section
noncomputable section
open Set
namespace NonparametricBayes

theorem quadratic_le_squareShare {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (b : ℝ) :
    2*b*|p-q| ≤ b^2*(p+q) + 4*squareShare p q - 3*p + q := by
  by_cases h : p+q = 0
  · simp [show p = 0 by linarith,show q = 0 by linarith,squareShare]
  have hh : 0 < p+q := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have h1 := sq_nonneg (b*(p+q)-|p-q|)
  rw [sub_sq,sq_abs] at h1
  unfold squareShare
  field_simp
  nlinarith

def levelVariation (p q : List Bool → ℝ) (n : ℕ) :=
  ∑ l ∈ binaryLevel n, |p l - q l|

variable {p q t u : List Bool → ℝ} {G : Set (List Bool)}

theorem sq_levelVariation_le (hp : BinaryFlow p t) (hq : BinaryFlow q u)
    (hg : ∀ b l, b::l ∈ G → l ∈ G) (n : ℕ) :
    levelVariation p q n ^ 2 ≤ 8 *
      ((∑ k ∈ Finset.range n, levelCharge G p (fun j => binaryGap (t j) (u j)) k) +
        ∑ l ∈ binaryLevel n, Gᶜ.indicator p l) := by
  let b := levelVariation p q n / 2
  have h := Finset.sum_le_sum (s := binaryLevel n)
    (fun l _ => quadratic_le_squareShare (hp.2 l).1 (hq.2 l).1 b)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.mul_sum,
    hp.sum_binaryLevel_eq_one,hq.sum_binaryLevel_eq_one] at h
  have hv := full_share_le hp hq hg n
  unfold b levelVariation at *
  linarith

theorem midpoint_affinity_le {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (t-1/2)^2 ≤ 8*(1 - Real.sqrt t * Real.sqrt (1/2) - Real.sqrt (1-t) * Real.sqrt (1/2)) := by
  have hu := sub_nonneg.mpr ht.2
  have hv : 0 ≤ (1:ℝ)/2 := by norm_num
  have ha : (Real.sqrt t + Real.sqrt (1/2))^2 ≤ 4 := by
    have h1 : Real.sqrt t ≤ 1 := (Real.sqrt_le_sqrt ht.2).trans_eq Real.sqrt_one
    have h2 : Real.sqrt (1/2) ≤ 1 := (Real.sqrt_le_sqrt (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq Real.sqrt_one
    nlinarith [Real.sqrt_nonneg t,Real.sqrt_nonneg (1/2)]
  have he : t-1/2 = (Real.sqrt t - Real.sqrt (1/2))*(Real.sqrt t + Real.sqrt (1/2)) := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt ht.1,Real.sq_sqrt hv]
  rw [he,mul_pow]
  refine (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ?_
  nlinarith [Real.sq_sqrt ht.1,Real.sq_sqrt hv,Real.sq_sqrt hu,
    sq_nonneg (Real.sqrt (1-t)-Real.sqrt (1/2))]

def midpointWeight (p : List Bool → ℝ) (l : List Bool) :=
  Real.sqrt (p l) * Real.sqrt ((1/2:ℝ)^l.length)

theorem BinaryFlow.affinity_increment_le (hp : BinaryFlow p t) (l : List Bool) :
    midpointWeight p l * (t l-1/2)^2 ≤
      8*(midpointWeight p l - (midpointWeight p (false::l) + midpointWeight p (true::l))) := by
  have h := mul_le_mul_of_nonneg_left (midpoint_affinity_le (hp.2 l).2.1)
    (show 0 ≤ midpointWeight p l by unfold midpointWeight;positivity)
  apply h.trans_eq
  unfold midpointWeight
  rw [(hp.2 l).2.2.1,(hp.2 l).2.2.2,Real.sqrt_mul (hp.2 l).1,Real.sqrt_mul (hp.2 l).1]
  simp only [List.length_cons,pow_succ,Real.sqrt_mul (by positivity : 0 ≤ (1/2:ℝ)^l.length)]
  ring

theorem midpoint_charge_summable (hp : BinaryFlow p t)
    {M : ℝ} (hm : 0 ≤ M) (hg : ∀ l ∈ G, p l ≤ M * midpointWeight p l) :
    Summable (levelCharge G p (fun l => (t l-1/2)^2)) := by
  let a := fun n => ∑ l ∈ binaryLevel n, midpointWeight p l
  have hn (l) : 0 ≤ G.indicator (fun l => p l * (t l-1/2)^2) l :=
    by
      by_cases hl : l ∈ G
      · rw [indicator_of_mem hl];exact mul_nonneg (hp.2 l).1 (sq_nonneg _)
      rw [indicator_of_notMem hl]
  have hu (n) : levelCharge G p (fun l => (t l-1/2)^2) n ≤ 8*M * (a n - a (n+1)) := by
    unfold a levelCharge
    rw [sum_binaryLevel_succ,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hs := mul_le_mul_of_nonneg_left (hp.affinity_increment_le l) hm
    rw [show 8*M = M*8 by ring,mul_assoc]
    apply le_trans _ hs
    rw [← mul_assoc]
    by_cases hl : l ∈ G
    · rw [indicator_of_mem hl]
      exact mul_le_mul_of_nonneg_right (hg _ hl) (sq_nonneg _)
    rw [indicator_of_notMem hl]
    unfold midpointWeight
    positivity
  refine summable_of_sum_range_le (fun n => Finset.sum_nonneg (fun l _ => hn l))
    (c := 8*M*a 0) fun n => ?_
  apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hu i)).trans
  rw [← Finset.mul_sum,Finset.sum_range_sub']
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Finset.sum_nonneg
    (fun l _ => by unfold midpointWeight;positivity))) (by positivity)

end NonparametricBayes
