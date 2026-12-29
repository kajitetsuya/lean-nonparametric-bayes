/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TriangularSplit
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Truncated comparisons of binary tree laws
GV (2017), Theorem 7.16, pp. 175–176. Keep any prefix-closed
collection of nodes. Discarded nodes are charged their mass
under the first law, irrespective of the second law.
-/
@[expose] public section
noncomputable section
open Set
namespace NonparametricBayes

def binaryLevel (n : ℕ) := (List.finite_length_eq Bool n).toFinset

theorem mem_binaryLevel_iff_length_eq {n : ℕ} {l : List Bool} : l ∈ binaryLevel n ↔ l.length =
    n := by
  simp [binaryLevel]

theorem binaryLevel_zero : binaryLevel 0 = {[]} := by
  ext
  simp [mem_binaryLevel_iff_length_eq]

theorem binaryLevel_succ (n : ℕ) :
    binaryLevel (n+1) = (binaryLevel n).image (List.cons false) ∪
      (binaryLevel n).image (List.cons true) := by
  classical
  ext l
  cases l with
  | nil => simp [mem_binaryLevel_iff_length_eq]
  | cons b t => cases b <;> simp [mem_binaryLevel_iff_length_eq]

theorem sum_binaryLevel_succ (n : ℕ) (f : List Bool → ℝ) :
    (∑ l ∈ binaryLevel (n+1), f l) =
      ∑ l ∈ binaryLevel n, (f (false::l) + f (true::l)) := by
  have hd : Disjoint ((binaryLevel n).image (List.cons false))
      ((binaryLevel n).image (List.cons true)) := by
    apply Finset.disjoint_left.mpr
    intro l h1 h2
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_,_,h⟩ := Finset.mem_image.mp h2
    cases h
  rw [binaryLevel_succ,Finset.sum_union hd,Finset.sum_image,Finset.sum_image,Finset.sum_add_distrib]
  all_goals exact fun _ _ _ _ h => (List.cons.inj h).2

def BinaryFlow (p t : List Bool → ℝ) : Prop :=
  p [] = 1 ∧ ∀ l, 0 ≤ p l ∧ t l ∈ Icc (0:ℝ) 1 ∧
    p (false::l) = p l*t l ∧ p (true::l) = p l*(1-t l)

def binaryGap (t u : ℝ) := splitGap t u + splitGap (1-t) (1-u)

def levelCharge (G : Set (List Bool)) (p : List Bool → ℝ) (f : List Bool → ℝ) (n : ℕ) :=
  ∑ l ∈ binaryLevel n, G.indicator (fun j => p j * f j) l

variable {p q t u : List Bool → ℝ} {G : Set (List Bool)}

theorem BinaryFlow.sum_binaryLevel_eq_one (hp : BinaryFlow p t) (n : ℕ) :
    ∑ l ∈ binaryLevel n, p l = 1 := by
  induction n with
  | zero => simp [binaryLevel_zero,hp.1]
  | succ k ih =>
    rw [sum_binaryLevel_succ,← ih]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hp.2 l).2.2.1,(hp.2 l).2.2.2];ring

theorem retained_share_le (hp : BinaryFlow p t) (hq : BinaryFlow q u)
    (hg : ∀ b l, b::l ∈ G → l ∈ G) (n : ℕ) :
    (∑ l ∈ binaryLevel n, G.indicator (fun j => squareShare (p j) (q j)) l) ≤
      1/2 + ∑ k ∈ Finset.range n, levelCharge G p (fun j => binaryGap (t j) (u j)) k := by
  let f := fun j => squareShare (p j) (q j)
  have hnn (l) : 0 ≤ f l := (squareShare_mem_Icc_zero (hp.2 l).1 (hq.2 l).1).1
  have hl (l) : G.indicator f l ≤ f l := by
    by_cases hx : l ∈ G
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx]
    exact hnn l
  induction n with
  | zero =>
    have he : f [] = 1/2 := by norm_num [f,squareShare,hp.1,hq.1]
    simpa only [binaryLevel_zero,Finset.sum_singleton,Finset.range_zero,Finset.sum_empty,
      add_zero] using (hl []).trans_eq he
  | succ k ih =>
    rw [Finset.sum_range_succ,← add_assoc]
    refine le_trans ?_ (add_le_add ih le_rfl)
    rw [sum_binaryLevel_succ,levelCharge,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hx : l ∈ G
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      apply (add_le_add (hl _) (hl _)).trans
      obtain ⟨ha,ht,h0,h1⟩ := hp.2 l
      obtain ⟨hb,hu,h2,h3⟩ := hq.2 l
      unfold f
      rw [h0,h1,h2,h3]
      exact squareShare_binary_le ha hb ht hu
    rw [indicator_of_notMem hx,indicator_of_notMem hx,
      indicator_of_notMem (mt (hg false l) hx),indicator_of_notMem (mt (hg true l) hx)]

theorem full_share_le (hp : BinaryFlow p t) (hq : BinaryFlow q u)
    (hg : ∀ b l, b::l ∈ G → l ∈ G) (n : ℕ) :
    (∑ l ∈ binaryLevel n, squareShare (p l) (q l)) ≤
      (1/2 + ∑ k ∈ Finset.range n, levelCharge G p (fun j => binaryGap (t j) (u j)) k) +
        ∑ l ∈ binaryLevel n, Gᶜ.indicator p l := by
  refine le_trans ?_ (add_le_add (retained_share_le hp hq hg n) le_rfl)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases hl : l ∈ G
  · simp [hl]
  simpa [hl] using (squareShare_mem_Icc_zero (hp.2 l).1 (hq.2 l).1).2

end NonparametricBayes
