/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Bounds by mixed coordinates
GV (2017), (9.9)–(9.10), p. 241. Summing over ordered coordinate
words avoids choosing a representative for permutations of
partial derivatives. This may enlarge a dimension-dependent constant.
-/
@[expose] public section
open Finset Real
open scoped RealInnerProductSpace
namespace NonparametricBayes

theorem multilinear_coordinate_bound {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {j : ℕ} (b : OrthonormalBasis I ℝ E) (F : E [×j]→L[ℝ] ℝ) :
    ‖F‖ ≤ ∑ w : Fin j → I, |F (fun i => b (w i))| := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro v
  have he : F v = ∑ w : Fin j → I, F (fun i => b.repr (v i) (w i) • b (w i)) := by
    simpa only [b.sum_repr] using F.map_sum (fun i l => b.repr (v i) l • b l)
  rw [he,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [F.map_smul_univ (fun i => b.repr (v i) (w i)) (fun i => b (w i)),norm_smul,
    Real.norm_eq_abs (F _),mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [b.repr_apply_apply]
  simpa only [b.norm_eq_one,one_mul] using norm_inner_le_norm (𝕜 := ℝ) (b (w i)) (v i)

theorem finite_power_sum_bound {I : Type*} [Fintype I] {f : I → ℝ}
    (hf : ∀ i, 0 ≤ f i) {q : ℝ} (hq : 0 < q) :
    (∑ i, f i)^q ≤ (Fintype.card I : ℝ)^q*∑ i, (f i)^q := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => simp [zero_rpow hq.ne']
  | inr h =>
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have hl : (∑ j, f j) ≤ (Fintype.card I : ℝ)*f i :=
      (sum_le_sum hm).trans_eq (by simp)
    refine (rpow_le_rpow (sum_nonneg fun _ _ => hf _) hl hq.le).trans ?_
    rw [mul_rpow (Nat.cast_nonneg _) (hf i)]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => (f j)^q) (fun j _ => rpow_nonneg (hf j) _) hi)
      (by positivity)

end NonparametricBayes
