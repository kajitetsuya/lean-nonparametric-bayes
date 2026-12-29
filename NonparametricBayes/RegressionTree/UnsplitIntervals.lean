/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.BoxLeakage

/-! # Approximation lower bounds from missing cuts
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1(ii), (iv), and (v), PDF p. 21. Two points
in the same comparison cell have identical routing in every
axis-aligned tree using the available cuts. On an unsplit interval
any constant incurs an explicit integrated error.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

def indistinguishable (Z : Set ℝ) (x y : ℝ) := ∀ t ∈ Z, (x ≤ t ↔ y ≤ t)

def respects (Z : Set ℝ) (h : ℝ → ℝ) := ∀ x y, indistinguishable Z x y → h x = h y

theorem respects_const (Z : Set ℝ) (a : ℝ) : respects Z (fun _ => a) :=
  fun _ _ _ => rfl

theorem respects_split {Z : Set ℝ} {f g : ℝ → ℝ} (hf : respects Z f) (hg : respects Z g)
    {t : ℝ} (ht : t ∈ Z) :
    respects Z (fun x => if x ≤ t then f x else g x) := by
  intro x y h
  simp only [h t ht,hf x y h,hg x y h]

theorem respects_add {Z : Set ℝ} {f g : ℝ → ℝ} (hf : respects Z f) (hg : respects Z g) :
    respects Z (fun x => f x+g x) := fun x y h => congrArg₂ (· + ·) (hf x y h) (hg x y h)

def linearError (u s : ℝ) (h : ℝ → ℝ) (y : ℝ) := ENNReal.ofReal ((u+s*y-h y)^2)

theorem le_interval_error {a w s : ℝ} (hw : 0 < w) (hs : 0 ≤ s)
    (u v : ℝ) (h : ℝ → ℝ) (he : ∀ y ∈ Ioo a (a+w), h y = v) :
    ENNReal.ofReal (s^2*w^3/64) ≤ ∫⁻ y in Ioo a (a+w), linearError u s h y := by
  have aux (b : ℝ) (hb : a ≤ b) (hc : b+w/4 ≤ a+w)
      (hd : ∀ y ∈ Ioo b (b+w/4), s*w/4 ≤ |u+s*y-v|) :
      ENNReal.ofReal (s^2*w^3/64) ≤ ∫⁻ y in Ioo a (a+w), linearError u s h y := by
    have hi : Ioo b (b+w/4) ⊆ Ioo a (a+w) := Ioo_subset_Ioo hb hc
    refine le_trans ?_ (lintegral_mono_set hi)
    have hq : (∫⁻ _y in Ioo b (b+w/4), ENNReal.ofReal ((s*w/4)^2)) =
        ENNReal.ofReal (s^2*w^3/64) := by
      rw [setLIntegral_const,Real.volume_Ioo,← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      ring
    rw [← hq]
    refine setLIntegral_mono' measurableSet_Ioo fun y hy => ENNReal.ofReal_le_ofReal ?_
    rw [he y (hi hy)]
    exact (pow_le_pow_left₀ (by positivity) (hd y hy) 2).trans_eq (sq_abs _)
  rcases le_total v (u+s*(a+w/2)) with hv|hv
  · refine aux (a+3*w/4) (by linarith) (by linarith) fun y hy =>
      le_trans ?_ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left hy.1.le hs]
  refine aux a le_rfl (by linarith) fun y hy => le_trans ?_ (neg_le_abs _)
  linarith [mul_le_mul_of_nonneg_left hy.2.le hs]

def gap (c : ℝ) (k : ℕ) := Ioo ((k:ℝ)*c+c/2) (((k:ℝ)+1)*c)

theorem gap_disjoint {c : ℝ} (hc : 0 < c) {i j : ℕ} (h : i < j) :
    Disjoint (gap c i) (gap c j) := by
  have he : (i:ℝ)+1 ≤ j := by exact_mod_cast show i+1 ≤ j from h
  exact Set.disjoint_left.mpr fun _ hi hj => by
    linarith [hi.2,hj.1,mul_le_mul_of_nonneg_right he hc.le]

theorem le_gap_error {c s : ℝ} {N : ℕ} (hc : 0 < c) (hs : 0 ≤ s) (hN : N*c = 1)
    (u : ℝ) (h : ℝ → ℝ) (he : ∀ k < N, ∃ v, ∀ y ∈ gap c k, h y = v) :
    ENNReal.ofReal (s^2*c^2/512) ≤ ∫⁻ y in Icc (0:ℝ) 1, linearError u s h y := by
  have hi : (⋃ k ∈ Finset.range N, gap c k) ⊆ Icc 0 1 := by
    intro y hy
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hy
    have hh : (i:ℝ)+1 ≤ N := by exact_mod_cast show i+1 ≤ N from Finset.mem_range.mp hi
    exact ⟨le_trans (by positivity) h.1.le,h.2.le.trans
      ((mul_le_mul_of_nonneg_right hh hc.le).trans_eq hN)⟩
  have hd : Set.PairwiseDisjoint (↑(Finset.range N)) (gap c) := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with he|he
    · exact gap_disjoint hc he
    exact (gap_disjoint hc he).symm
  refine le_trans ?_ (lintegral_mono_set hi)
  rw [lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ioo)]
  refine le_trans (b := ∑ _i ∈ Finset.range N, ENNReal.ofReal (s^2*(c/2)^3/64)) ?_ ?_
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact le_of_eq (congrArg ENNReal.ofReal (by
      linarith [congrArg (fun r : ℝ => r*(s^2*c^2)) hN]))
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨v,hv⟩ := he i (Finset.mem_range.mp hi)
  have hh : gap c i = Ioo ((i:ℝ)*c+c/2) ((i:ℝ)*c+c/2+c/2) := by
    unfold gap
    congr 1;ring
  rw [hh] at hv ⊢
  exact le_interval_error (half_pos hc) hs u v h hv

end NonparametricBayes.RegressionTree
