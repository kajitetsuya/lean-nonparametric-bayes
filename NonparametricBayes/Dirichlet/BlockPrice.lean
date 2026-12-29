/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ClassPlan
public import NonparametricBayes.Dirichlet.ClusterSum

/-! # Block weights and deletion of the first index
GV (2017), Proposition 4.7, (4.14), p. 65. The power of the
base measure is implicit in the unnormalized integrals. One
factorial counts the choices of parent inside each block.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {n : ℕ} {X : Type*}

def classSize (p : ClassPlan n) (j : Fin n) : ℕ :=
  ∑ i, if p.root i = j then 1 else 0

theorem classSize_pos (p : ClassPlan n) (j : p.Label) : 0 < classSize p j := by
  unfold classSize
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨j,Finset.mem_univ _,by simp [j.property]⟩

def blockFactor (p : ClassPlan n) (f : Fin n → X → ℝ≥0∞) (j : Fin n) (x : X) :=
  ∏ i, if p.root i = j then f i x else 1

variable [MeasurableSpace X]

def blockPrice (α : Measure X) (p : ClassPlan n) (f : Fin n → X → ℝ≥0∞) (j : Fin n) :=
  if p.root j = j then
    ((classSize p j - 1).factorial : ℝ≥0∞) * ∫⁻ x, blockFactor p f j x ∂α
  else 1

def planPrice (α : Measure X) (p : ClassPlan n) (f : Fin n → X → ℝ≥0∞) :=
  ∏ j, blockPrice α p f j

variable (α : Measure X) (p : ClassPlan n) (g : X → ℝ≥0∞) (f : Fin n → X → ℝ≥0∞)

omit [MeasurableSpace X] in
theorem blockFactor_join (i j : Fin n) (x : X) :
    blockFactor p (joinFactor g f i) j x =
      (if p.root i = j then g x else 1) * blockFactor p f j x := by
  let a := fun k : Fin n => if k = i then (if p.root i = j then g x else 1) else 1
  have h (k : Fin n) :
      (if p.root k = j then joinFactor g f i k x else 1) =
        a k * (if p.root k = j then f k x else 1) := by
    by_cases he : k = i
    · subst k;by_cases ht : p.root i = j <;> simp [ht,a,joinFactor]
    · simp [he,a,joinFactor]
  unfold blockFactor
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp [a]

theorem planPrice_join (i : Fin n) :
    planPrice α p (joinFactor g f i) = planPrice α p (joinFactor g f (p.root i)) := by
  unfold planPrice blockPrice
  simp_rw [blockFactor_join,p.fixed_eq]

theorem planPrice_singleton :
    planPrice α (p.insert none) (Fin.cons g f) = (∫⁻ x, g x ∂α) * planPrice α p f := by
  rw [planPrice,Fin.prod_univ_succ]
  have he : blockPrice α (p.insert none) (Fin.cons g f) 0 = ∫⁻ x, g x ∂α := by
    have hs : classSize (p.insert none) 0 = 1 := by
      unfold classSize
      rw [Fin.sum_univ_succ]
      simp [ClassPlan.root_eq_succ_root,ClassPlan.root_eq_elim_zero]
    simp [blockPrice,hs,blockFactor,Fin.prod_univ_succ,ClassPlan.root_eq_succ_root,
        ClassPlan.root_eq_elim_zero]
  rw [he,planPrice]
  refine congrArg (_ * ·) (Finset.prod_congr rfl ?_)
  intro j _
  have hn := (Fin.succ_ne_zero j).symm
  have hs : classSize (p.insert none) j.succ = classSize p j := by
    unfold classSize
    rw [Fin.sum_univ_succ]
    simp [ClassPlan.root_eq_succ_root,ClassPlan.root_eq_elim_zero,hn]
  simp [blockPrice,hs,blockFactor,Fin.prod_univ_succ,ClassPlan.root_eq_succ_root,
      ClassPlan.root_eq_elim_zero,hn]

theorem planPrice_eq_classSize (i : p.Label) :
    planPrice α (p.insert (some i)) (Fin.cons g f) =
      (classSize p i : ℝ≥0∞) * planPrice α p (joinFactor g f i) := by
  have h (j : Fin n) :
      blockPrice α (p.insert (some i)) (Fin.cons g f) j.succ =
        (if j = i.val then (classSize p i : ℝ≥0∞) else 1) *
          blockPrice α p (joinFactor g f i) j := by
    have he : classSize (p.insert (some i)) j.succ =
        (if i.val = j then 1 else 0) + classSize p j := by
      unfold classSize
      rw [Fin.sum_univ_succ]
      simp [ClassPlan.root_eq_elim_zero,ClassPlan.root_eq_succ_root]
    have ht : blockFactor (p.insert (some i)) (Fin.cons g f) j.succ =
        blockFactor p (joinFactor g f i) j := by
      funext x
      rw [blockFactor_join,i.property]
      simp [blockFactor,Fin.prod_univ_succ,ClassPlan.root_eq_elim_zero,ClassPlan.root_eq_succ_root]
    by_cases hij : i.val = j
    · subst j
      have hfac : (classSize p i).factorial = classSize p i * (classSize p i-1).factorial := by
        have hpos := classSize_pos p i
        exact (Nat.mul_factorial_pred hpos.ne').symm
      simp [blockPrice,he,ht,i.property,ClassPlan.root_eq_succ_root,hfac,mul_assoc]
    · simp [blockPrice,he,ht,hij,Ne.symm hij,ClassPlan.root_eq_succ_root]
  rw [planPrice,Fin.prod_univ_succ]
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp [blockPrice,ClassPlan.root_eq_elim_zero,planPrice]

end NonparametricBayes
