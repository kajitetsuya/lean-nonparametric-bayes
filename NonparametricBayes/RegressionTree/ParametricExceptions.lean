/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.EstimationSeparation

/-! # Only countably many truths can beat fixed-resolution testing
Jeong and Ročková, arXiv:2008.06620v5, Theorems 2 and 4, PDF pp. 27 and 35. A quadratic upper
bound on pairwise information is enough, even with a sample-size
dependent action space, experiment, loss, and decision kernel.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open InformationTheory
open scoped Topology

theorem countable_spacing (s : Set ℝ) (m : ℕ)
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → 1 ≤ |u-v| *(m+1:ℝ)) :
    s.Countable := by
  let F := fun x : ℝ => ⌊x*(m+1:ℝ)⌋
  refine Set.countable_of_injective_of_countable_image (f := F) ?_ (Set.to_countable _)
  intro x hx y hy he
  by_contra hne
  have hh := h x hx y hy hne
  rw [← abs_of_pos (by positivity : 0 < (m:ℝ)+1),← abs_mul,sub_mul] at hh
  have hu : x*(m+1:ℝ) < F x+1 := Int.lt_floor_add_one _
  have hv : y*(m+1:ℝ) < F y+1 := Int.lt_floor_add_one _
  have hx' : (F x:ℝ) ≤ x*(m+1:ℝ) := Int.floor_le _
  have hy' : (F y:ℝ) ≤ y*(m+1:ℝ) := Int.floor_le _
  rw [he] at hx' hu
  exact (not_lt_of_ge hh) (abs_lt.mpr ⟨by linarith,by linarith⟩)

variable {X Θ : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Θ n)]
    (P : ∀ n, ℝ → Measure (X n)) [∀ n u, IsProbabilityMeasure (P n u)]
    (R : ∀ n, Kernel (X n) (Θ n)) [∀ n, IsMarkovKernel (R n)]
    (D : ∀ n, Θ n → ℝ → ℝ)

def fastTruth : Set ℝ :=
  {u | ∃ K : ℕ, Tendsto (fun n : ℕ => ∫⁻ x, R n x
    {θ | (K:ℝ) < √(n:ℝ)*D n θ u} ∂P n u) atTop (𝓝 0)}

theorem countable_fast (hd : ∀ n u, Measurable fun θ => D n θ u)
    (ht : ∀ n θ u v, |u-v| ≤ D n θ u + D n θ v)
    {C : ℝ} (hc : 0 ≤ C)
    (hk : ∀ n u v, klDiv (P n u) (P n v) ≤ ENNReal.ofReal (C*n*(u-v)^2)) :
    (fastTruth P R D).Countable := by
  unfold fastTruth
  rw [ofPred_exists]
  refine Set.countable_iUnion fun K => ?_
  let B := C*((2*(K:ℝ)+1)^2+1)
  obtain ⟨δ,hδ,hsep⟩ := exists_separation_level B (by unfold B;positivity)
  let A := fun (n : ℕ) u => {θ | (K:ℝ) < √(n:ℝ)*D n θ u}
  have hm (n u) : MeasurableSet (A n u) := measurableSet_lt measurable_const
    (measurable_const.mul (hd n u))
  let S := fun m : ℕ => {u | ∀ n ≥ m, (R n ∘ₘ P n u) (A n u) ≤ δ}
  have hs (m) : (S m).Countable := by
    apply countable_spacing _ m
    intro u hu v hv hne
    by_contra! he
    obtain ⟨n,hn,hr,hb⟩ := exists_size hne he K
    have hkl : klDiv (R n ∘ₘ P n u) (R n ∘ₘ P n v) ≤ ENNReal.ofReal B := by
      refine (klDiv_comp_right_le _ _ _).trans ((hk n u v).trans (ENNReal.ofReal_le_ofReal ?_))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hc
    have ha : (A n u)ᶜ ⊆ A n v := by
      intro θ hθ
      have hl : √(n:ℝ)*D n θ u ≤ K := le_of_not_gt
        (show ¬ (K:ℝ) < √(n:ℝ)*D n θ u from hθ)
      change (K:ℝ) < √(n:ℝ)*D n θ v
      linarith [mul_le_mul_of_nonneg_left (ht n θ u v) (sqrt_nonneg (n:ℝ))]
    have hh := hsep (R n ∘ₘ P n u) (R n ∘ₘ P n v) (A n u)ᶜ (hm _ _).compl hkl
      (by rw [compl_compl];exact hu n hn)
    exact hh.not_ge ((measure_mono ha).trans (hv n hn))
  refine (Set.countable_iUnion hs).mono ?_
  intro u hu
  obtain ⟨m,h⟩ := eventually_atTop.mp (hu.eventually (ge_mem_nhds hδ))
  refine mem_iUnion.mpr ⟨m,?_⟩
  intro n hn
  rw [Measure.bind_apply (hm n u) (R n).aemeasurable]
  exact h n hn

end NonparametricBayes.RegressionTree
