/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import NonparametricBayes.PolyaTree.DepthBudget
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Geometric series on a product lattice
Han, arXiv:1704.07513v3, Assumption B, (2.5), PDF pp. 6–7.
A pair (i,j) stores the positive lattice point (i+1,j+1).
The orthant at m is enumerated without repetition by k ↦ m+k.
-/
@[expose] public section
noncomputable section
open Real Set Filter
namespace NonparametricBayes.LatticeCounterexample

/-- A pair of model indices. -/
abbrev Label := ℕ × ℕ

def size (m : Label) : ℝ := (m.1:ℝ)+m.2+2

def price (t : ℝ) (m : Label) := t * size m

def dilate (h : ℕ) (m : Label) : Label := ((m.1+1)*h-1,(m.2+1)*h-1)

theorem size_ge (m : Label) : 2 ≤ size m := by
  unfold size
  linarith [Nat.cast_nonneg (α := ℝ) m.1,Nat.cast_nonneg (α := ℝ) m.2]

theorem price_ge {t : ℝ} (ht : 0 ≤ t) (m : Label) : 2*t ≤ price t m := by
  rw [price,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (size_ge _) ht

theorem dilate_price_eq {h : ℕ} (hh : 1 ≤ h) (m : Label) (t : ℝ) :
    price t (dilate h m) = h * price t m := by
  have aux (i : ℕ) : 1 ≤ (i+1)*h := Nat.mul_pos (by omega) hh
  simp only [dilate,price,size,Nat.cast_sub (aux _),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem add_injective_and_range_add_eq_Ici (m : Label) : Function.Injective (fun k : Label => m+k) ∧
    range (fun k : Label => m+k) = Ici m := by
  refine ⟨fun _ _ h => add_left_cancel h,?_⟩
  ext k
  simp only [mem_range,mem_Ici]
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  intro hk
  exact ⟨k-m,Prod.ext (Nat.add_sub_of_le hk.1) (Nat.add_sub_of_le hk.2)⟩

theorem hasSum_exp_neg_price {t : ℝ} (ht : 2 ≤ t) (m : Label) :
    HasSum (fun k : Label => exp (-price t (m+k)))
      (exp (-price t m)*((1-exp (-t))⁻¹)^2) := by
  have hs := hasSum_geometric_of_lt_one (exp_pos (-t)).le (exp_lt_one_iff.mpr (by linarith : -t < 0))
  have hp := hs.mul hs (hs.summable.mul_of_nonneg hs.summable
    (fun _ => by positivity) (fun _ => by positivity))
  rw [sq]
  convert hp.mul_left (exp (-price t m)) using 1
  ext k
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add,← exp_add]
  simp only [price,size,Prod.fst_add,Prod.snd_add,Nat.cast_add]
  ring_nf

theorem geometric_factor_le {t : ℝ} (ht : 2 ≤ t) : ((1-exp (-t))⁻¹)^2 ≤ 2 := by
  have he : 4 ≤ exp t := by
    have h : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    calc
      _ ≤ exp 1*exp 1 := by nlinarith
      _ = exp (1+1) := (exp_add _ _).symm
      _ ≤ exp t := exp_le_exp.mpr (by linarith)
  have hq : exp (-t) ≤ 1/4 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have hu : (1-exp (-t))⁻¹ ≤ 4/3 := by
    rw [inv_eq_one_div,div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hp : 0 < 1-exp (-t) := by linarith
  nlinarith [inv_pos.mpr hp]

theorem complexity_tail_le {t α : ℝ} (ht : 2 ≤ α*t) (m : Label) {h : ℕ} (hh : 1 ≤ h) :
    (∑' k : Label, exp (-α*price t (dilate h m+k))) ≤ 2*exp (-α*h*price t m) := by
  have he (k) : -α*price t k = -price (α*t) k := by unfold price;ring
  simp_rw [he]
  rw [(hasSum_exp_neg_price ht _).tsum_eq,dilate_price_eq hh]
  have hi : -(h*price (α*t) m) = -α*h*price t m := by unfold price;ring
  rw [hi,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (geometric_factor_le ht) (exp_pos _).le

end NonparametricBayes.LatticeCounterexample
