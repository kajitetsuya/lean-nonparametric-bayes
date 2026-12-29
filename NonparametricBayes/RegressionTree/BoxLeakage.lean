/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.TreeCells
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # An explicit measure bound for mismatched routes
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1, PDF p. 21 and Appendix A.1, pp. 41–42. Bound
coordinate slabs inside the true boxes, without dividing by
the width of the fitted boxes. Open and closed faces are allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

variable {I : Type*} [Fintype I]

theorem side_miss_le {a b c w : ℝ} {S T : Set ℝ} (hc : 0 ≤ c) (hw : 0 < w)
    (hab : w ≤ b-a) (hl : Ioo a b ⊆ S) (hu : S ⊆ Icc a b)
    (ht : Ioo (a+c) (b-c) ⊆ T) :
    volume (S \ T) ≤ ENNReal.ofReal (2*c/w)*volume S := by
  have he : S \ T ⊆ Icc a (a+c) ∪ Icc (b-c) b := by
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := hu hx.1
    by_cases h : x ≤ a+c
    · exact .inl ⟨hx₁,h⟩
    exact .inr ⟨le_of_not_gt (fun hh => hx.2 (ht ⟨lt_of_not_ge h,hh⟩)),hx₂⟩
  refine (measure_mono he).trans ((measure_union_le _ _).trans
    (le_trans ?_ (mul_le_mul' le_rfl (measure_mono hl))))
  rw [Real.volume_Icc,Real.volume_Icc,Real.volume_Ioo,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hw]
  nlinarith

theorem box_slab_le (P : I → Measure ℝ) [∀ i, SigmaFinite (P i)]
    (A B : I → Set ℝ) (i : I) {u : ℝ≥0∞}
    (hi : P i (A i \ B i) ≤ u*P i (A i)) :
    Measure.pi P (univ.pi (Function.update A i (A i \ B i))) ≤
      u * Measure.pi P (univ.pi A) := by
  rw [Measure.pi_pi,Measure.pi_pi,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => P j (A j)) (Finset.mem_univ i),
    Function.update_self,← mul_assoc]
  refine mul_le_mul' hi (le_of_eq (Finset.prod_congr rfl fun j hj => ?_))
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem box_miss_le (P : I → Measure ℝ) [∀ i, SigmaFinite (P i)]
    (A B : I → Set ℝ) (S : Finset I) {u : ℝ≥0∞}
    (hs : ∀ i ∉ S, A i ⊆ B i)
    (ht : ∀ i ∈ S, P i (A i \ B i) ≤ u*P i (A i)) :
    Measure.pi P (univ.pi A \ univ.pi B) ≤ S.card*u*Measure.pi P (univ.pi A) := by
  let F := fun i => univ.pi (Function.update A i (A i \ B i))
  have he : univ.pi A \ univ.pi B ⊆ ⋃ i ∈ S, F i := by
    rintro x ⟨ha,hb⟩
    simp only [Set.mem_pi,mem_univ,true_implies] at ha hb
    push Not at hb
    obtain ⟨i,hi⟩ := hb
    refine mem_iUnion₂.mpr ⟨i,by by_contra h;exact hi (hs i h (ha i)),?_⟩
    intro j _
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨ha _,hi⟩
    rw [Function.update_of_ne hj]
    exact ha _
  refine (measure_mono he).trans ((measure_biUnion_finset_le _ _).trans ?_)
  exact (Finset.sum_le_sum (fun i hi => box_slab_le P A B i (ht i hi))).trans_eq
    (by simp [nsmul_eq_mul,mul_assoc])

theorem total_miss_le {R X : Type*} [Fintype R] [MeasurableSpace X]
    {μ : Measure X} {A B : R → Set X} {u : ℝ≥0∞}
    (hm : ∀ i, μ (A i \ B i) ≤ u*μ (A i)) (ha : (∑ i, μ (A i)) ≤ 1)
    {D : Set X} (hd : D ⊆ ⋃ i, A i \ B i) :
    μ D ≤ u := by
  refine (measure_mono hd).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun i _ => hm i).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul' le_rfl ha).trans_eq (mul_one _)

end NonparametricBayes.RegressionTree
