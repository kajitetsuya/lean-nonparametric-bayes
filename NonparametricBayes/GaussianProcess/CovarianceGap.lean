/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.BoxProbability

/-! # Separated evaluations of a Gaussian covariance kernel
GV (2017), Theorem 11.57, p. 345. A matrix with diagonal one
and uniformly small absolute row sums off the diagonal has a
dimension-free quadratic lower bound. Apply it to equally
spaced evaluations of the squared exponential kernel.
-/
@[expose] public section
noncomputable section
open Real Set
namespace NonparametricBayes

variable {J : Type*} [Fintype J]

def gridVariance (K : J → J → ℝ) (t : J → ℝ) :=
  ∑ i, ∑ j, t i*t j*K i j

theorem rowEnergy_div_two_le_gridVariance (K : J → J → ℝ) (hd : ∀ i, K i i = 1)
    (hs : ∀ i j, K i j = K j i)
    (hr : ∀ i, ∑ j, |K i j| ≤ 3/2) (t : J → ℝ) :
    rowEnergy t/2 ≤ gridVariance K t := by
  classical
  have h (i j) : (if j = i then 4*(t i)^2 else 0) ≤
      2*(t i*t j*K i j) + (t i)^2*|K i j| + (t j)^2*|K j i| := by
    by_cases he : j = i
    · subst j; rw [ite_eq_left rfl,hd,abs_one]; exact le_of_eq (by ring)
    rw [ite_eq_right he,hs j i]
    rcases le_total 0 (K i j) with hz|hz
    · rw [abs_of_nonneg hz]
      linarith [mul_nonneg (sq_nonneg (t i+t j)) hz]
    rw [abs_of_nonpos hz]
    linarith [mul_nonneg (sq_nonneg (t i-t j)) (neg_nonneg.mpr hz)]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  have hu : (∑ i, ∑ j, (t i)^2*|K i j|) ≤ 3/2*rowEnergy t := by
    rw [rowEnergy,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum,mul_comm (3/2:ℝ)]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have hv : (∑ i, ∑ j, (t j)^2*|K j i|) ≤ 3/2*rowEnergy t := by
    rw [Finset.sum_comm]
    exact hu
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_add_distrib] at he
  unfold rowEnergy at *
  unfold gridVariance
  simp only [← Finset.mul_sum] at he hu hv
  linarith

omit [Fintype J] in
theorem geometric_gap_sum_le {k : ℕ} (S : Finset J) (f : J → ℕ)
    (hf : ∀ i ∈ S, f i < k) (hi : InjOn f (S : Set J)) :
    (∑ i ∈ S, (1/8:ℝ)^(f i+1)) ≤ 1/4 := by
  have hsub : S.image f ⊆ Finset.range k := by
    intro n hn
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (hf i h)
  have hu : (∑ i ∈ Finset.range k, (1/8:ℝ)^(i+1)) ≤ 1/4 := by
    simp_rw [pow_succ,← Finset.sum_mul]
    have he := geom_sum_mul (1/8:ℝ) k
    linarith [show 0 ≤ (1/8:ℝ)^k by positivity]
  refine le_trans ?_ hu
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (1/8:ℝ)^(i+1))
    hsub (fun _ _ _ => by positivity)
  rwa [Finset.sum_image hi] at hh

def squaredExp (x y : ℝ) := exp (-(x-y)^2/2)

theorem squaredExp_symm (x y : ℝ) : squaredExp x y = squaredExp y x := by
  unfold squaredExp
  rw [sub_sq_comm]

theorem abs_squaredExp_le {s : ℝ} (hs : 4 ≤ s) {i j : ℕ} (h : i < j) :
    |squaredExp (s*i) (s*j)| ≤ (1/8:ℝ)^((j-i-1)+1) := by
  have hk : 1 ≤ j-i := by omega
  have hh : 1 ≤ ((j-i:ℕ):ℝ) := by exact_mod_cast hk
  have hx : (s*i-s*j)^2 = s^2*((j-i:ℕ):ℝ)^2 := by
    rw [Nat.cast_sub h.le];ring
  have hu : exp (-8) ≤ (1/8:ℝ) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 8])
  rw [squaredExp,abs_of_pos (exp_pos _),hx,Nat.sub_add_cancel hk]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hu (j-i))
  rw [← exp_natCast_mul]
  apply exp_le_exp.mpr
  have ht : 16 ≤ s^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ((j-i:ℕ):ℝ))]

theorem squaredExp_row_le {s : ℝ} (hs : 4 ≤ s) {k : ℕ} (i : Fin k) :
    (∑ j : Fin k, |squaredExp (s*i.val) (s*j.val)|) ≤ 3/2 := by
  let L := Finset.univ.filter (fun j : Fin k => j.val < i.val)
  let U := Finset.univ.filter (fun j : Fin k => i.val < j.val)
  let f := fun j : Fin k => |squaredExp (s*i.val) (s*j.val)|
  have hL : (∑ j ∈ L, f j) ≤ 1/4 := by
    refine le_trans ?_ (geometric_gap_sum_le (k := k) L (fun j => i.val-j.val-1)
      (fun j _ => by omega) ?_)
    · refine Finset.sum_le_sum fun j hj => ?_
      rw [show f j = |squaredExp (s*j.val) (s*i.val)| by unfold f;rw [squaredExp_symm]]
      exact abs_squaredExp_le hs (Finset.mem_filter.mp hj).2
    intro x hx y hy he
    have h := (Finset.mem_filter.mp hx).2
    have h' := (Finset.mem_filter.mp hy).2
    exact Fin.ext (by dsimp at he; omega)
  have hU : (∑ j ∈ U, f j) ≤ 1/4 := by
    refine le_trans ?_ (geometric_gap_sum_le (k := k) U (fun j => j.val-i.val-1)
      (fun j _ => by omega) ?_)
    · exact Finset.sum_le_sum fun j hj => abs_squaredExp_le hs (Finset.mem_filter.mp hj).2
    intro x hx y hy he
    have h := (Finset.mem_filter.mp hx).2
    have h' := (Finset.mem_filter.mp hy).2
    exact Fin.ext (by dsimp at he; omega)
  have he : (Finset.univ : Finset (Fin k)) = insert i (L ∪ U) := by
    ext j
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_union,L,U,Finset.mem_filter,true_and,true_iff]
    rcases lt_trichotomy j.val i.val with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Fin.ext h)
    exact Or.inr (Or.inr h)
  have hd : Disjoint L U := Finset.disjoint_left.mpr fun j hj hj' =>
    (Finset.mem_filter.mp hj).2.not_ge (Finset.mem_filter.mp hj').2.le
  change (∑ j, f j) ≤ _
  rw [he,Finset.sum_insert (by simp [L,U]),Finset.sum_union hd,
    show f i = 1 by simp [f,squaredExp]]
  linarith

end NonparametricBayes
