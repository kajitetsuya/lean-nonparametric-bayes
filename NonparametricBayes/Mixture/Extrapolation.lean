/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Extrapolating a smoother to bandwidth zero
GV (2017), Lemmas 9.10–9.11, pp. 242–244. Signed combinations
of bandwidths cancel the Taylor terms, without differentiating
the kernel or constructing an inverse differential operator.
-/
@[expose] public section
open Finset
namespace NonparametricBayes
variable {m : ℕ} {v w : Fin (m+1) → ℝ}

def Extrapolates (m : ℕ) (v w : Fin (m+1) → ℝ) : Prop :=
  ∀ k : Fin (m+1), (∑ i, w i*(v i)^k.val) = if k.val = 0 then 1 else 0

theorem exists_extrapolation (hv : Function.Injective v) :
    ∃ w, Extrapolates m v w := by
  let A : (Fin (m+1) → ℝ) →ₗ[ℝ] (Fin (m+1) → ℝ) :=
    { toFun := fun u k => ∑ i, u i*(v i)^k.val
      map_add' := by intros;ext;simp [add_mul,sum_add_distrib]
      map_smul' := by intros;ext;simp [mul_sum,mul_assoc] }
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv fun k => congrFun hu k
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective hi
    (fun k => if k.val = 0 then 1 else 0)
  exact ⟨w,fun k => congrFun hw k⟩

theorem Extrapolates.mass_eq_one (h : Extrapolates m v w) : ∑ i, w i = 1 := by
  simpa using h 0

theorem Extrapolates.evaluate_eq (h : Extrapolates m v w) (a : Fin (m+1) → ℝ) (s : ℝ) :
    (∑ i, w i*∑ k, a k*(s*v i)^k.val) = a 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (k : Fin (m+1)) :
      (∑ i, w i*(a k*(s*v i)^k.val)) = a k*s^k.val*(if k.val = 0 then 1 else 0) := by
    rw [← h k,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow];ring
  simp_rw [he]
  rw [sum_eq_single_of_mem (0 : Fin (m+1)) (mem_univ _)]
  · simp
  intro i _ hi
  have hne : i.val ≠ 0 := fun he => hi (Fin.ext he)
  simp [hne]

theorem Extrapolates.error_le (h : Extrapolates m v w) (a f : Fin (m+1) → ℝ) (s : ℝ)
    {e : Fin (m+1) → ℝ} (he : ∀ i, |f i-∑ k, a k*(s*v i)^k.val| ≤ e i) :
    |(∑ i, w i*f i)-a 0| ≤ ∑ i, |w i| * e i := by
  rw [← h.evaluate_eq a s,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

theorem Extrapolates.relative_le (h : Extrapolates m v w)
    {f : Fin (m+1) → ℝ} {p e : ℝ} (he : 0 ≤ e)
    (hf : ∀ i, |f i-p| ≤ p/(2*(1+∑ j, |w j|))+e) (hp : 0 ≤ p) :
    |(∑ i, w i*f i)-p| ≤ p/2+(1+∑ j, |w j|)*e := by
  have hw := h.mass_eq_one
  have hz : ∑ i, w i*p = p := by rw [← sum_mul,hw,one_mul]
  have hs : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ = |∑ i, w i*(f i-p)| := by simp only [mul_sub,sum_sub_distrib,hz]
    _ ≤ ∑ i, |w i| * (p/(2*(1+∑ j, |w j|))+e) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
    _ ≤ (1+∑ j, |w j|)*(p/(2*(1+∑ j, |w j|))+e) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    _ = _ := by
      rw [mul_add]
      congr 1
      field_simp

end NonparametricBayes
