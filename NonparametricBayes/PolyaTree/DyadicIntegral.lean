/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.DyadicRamp
public import NonparametricBayes.PolyaTree.HaarScale

/-! # Finite integration and the Haar increment formula
Castillo (2017), Theorem 2, p. 2079. Signed additive flows are
allowed, without bounded variation or absolute continuity.
Each integrated Haar level has at most one active term at x.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Finset Real
open scoped unitInterval Topology
namespace NonparametricBayes

def levelIntegral (q : List Bool → ℝ) (j : ℕ) (x : I) :=
  ∑ l ∈ binaryLevel j, q l*dyadicRamp l x

def tentLevel (z : List Bool → ℝ) (j : ℕ) (x : I) :=
  ∑ l ∈ binaryLevel j, z l/(2*(√2)^j)*dyadicTent l x

theorem tentLevel_apply (z : List Bool → ℝ) (j : ℕ) (x : I) :
    tentLevel z j x = z (pathNode (dyadicCode x) j)/(2*(√2)^j)*
      dyadicTent (pathNode (dyadicCode x) j) x := by
  apply sum_eq_single_of_mem (pathNode (dyadicCode x) j)
    (mem_binaryLevel_iff_length_eq.mpr (length_pathNode_eq _ _))
  intro l hl hne
  rw [dyadicTent_zero hl hne,mul_zero]

theorem continuous_tentLevel (z : List Bool → ℝ) (j : ℕ) : Continuous (tentLevel z j) := by
  unfold tentLevel
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_dyadicTent _)

theorem abs_tentLevel_le {z : List Bool → ℝ} {j : ℕ} {K : ℝ}
    (hz : ∀ l : List Bool, l.length = j → |z l| ≤ K) (x : I) :
    |tentLevel z j x| ≤ K/(2*(√2)^j) := by
  rw [tentLevel_apply,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*(√2)^j)]
  exact (mul_le_of_le_one_right (by positivity) (dyadicTent_le _ _)).trans
    (div_le_div_of_nonneg_right (hz _ (length_pathNode_eq _ _)) (by positivity))

theorem levelIntegral_succ {q : List Bool → ℝ}
    (h : ∀ l, q (false::l)+q (true::l) = q l) (j : ℕ) (x : I) :
    levelIntegral q (j+1) x = levelIntegral q j x + tentLevel (haarMass q) j x := by
  unfold levelIntegral tentLevel
  rw [sum_binaryLevel_succ,← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have he : haarMass q l/(2*(√2)^j) = (q (false::l)-q (true::l))/2 := by
    rw [haarMass,mem_binaryLevel_iff_length_eq.mp hl]
    field_simp
  rw [he,dyadicTent,← h l]
  have hi := dyadicRamp_add_dyadicRamp_eq l x
  linarith [congrArg (fun r => q (false::l)*r) hi,congrArg (fun r => q (true::l)*r) hi]

theorem levelIntegral_sum {q : List Bool → ℝ}
    (h : ∀ l, q (false::l)+q (true::l) = q l) (j : ℕ) (x : I) :
    levelIntegral q j x = q []*(x:ℝ) + ∑ k ∈ range j, tentLevel (haarMass q) k x := by
  induction j with
  | zero =>
    simp [levelIntegral,binaryLevel_zero,dyadicRamp,wordIndex,dyadicUnitRamp,
      min_eq_right x.property.2,max_eq_right x.property.1]
  | succ j ih => rw [levelIntegral_succ h,ih,sum_range_succ,add_assoc]

theorem binaryMass_add (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] (l : List Bool) :
    binaryMass P (false::l)+binaryMass P (true::l) = binaryMass P l := by
  obtain ⟨_,_,h₀,h₁⟩ := (binaryFlow_binaryMass P).2 l
  rw [h₀,h₁]
  ring

end NonparametricBayes
