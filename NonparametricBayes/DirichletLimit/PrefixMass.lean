/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.JoinedLaw

/-! # Cumulative masses under concatenation and restriction
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Absolute indices keep the comparison meaningful at both endpoints.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {n m N : ℕ}

def massTo (p : Fin n → ℝ) (k : ℕ) := ∑ i, if i.val < k then p i else 0

theorem massTo_measurable (k : ℕ) : Measurable (fun p : Fin n → ℝ => massTo p k) := by
  apply Finset.measurable_sum
  intro i _
  split_ifs <;> fun_prop

theorem massTo_eq_sum (p : Fin n → ℝ) : massTo p n = ∑ i, p i := by
  simp [massTo]

theorem massTo_zero (p : Fin n → ℝ) : massTo p 0 = 0 := by simp [massTo]

theorem massTo_mono {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) :
    Monotone (massTo p) := by
  intro a b hab
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> first | exact le_rfl | exact hp i | omega

theorem massTo_left_eq (p : Fin n → ℝ) (q : Fin m → ℝ) (v : ℝ) {k : ℕ} (hk : k ≤ n) :
    massTo (joinMass ((p,q),v)) k = v*massTo p k := by
  rw [massTo,Fin.sum_univ_add,massTo,Finset.mul_sum]
  have h (i : Fin m) : ¬ (Fin.natAdd n i).val < k := by simp;omega
  simp only [ite_eq_right (h _),Finset.sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [join_left_eq]
  change (if i.val < k then v*p i else 0) = _
  split_ifs <;> simp

theorem massTo_eq_add_one {p : Fin n → ℝ} (hp : ∑ i, p i = 1) (q : Fin m → ℝ)
    (v : ℝ) (k : ℕ) :
    massTo (joinMass ((p,q),v)) (n+k) = v+(1-v)*massTo q k := by
  rw [massTo,Fin.sum_univ_add,massTo,Finset.mul_sum]
  congr 1
  · have h (i : Fin n) : (Fin.castAdd m i).val < n+k := by simp;omega
    simp only [ite_eq_left (h _),join_left_eq,← Finset.mul_sum,hp,mul_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [join_right_eq]
  change (if n+i.val < n+k then (1-v)*q i else 0) = _
  simp only [Nat.add_lt_add_iff_left]
  split_ifs <;> simp

def restrictWeights (h : n ≤ N) (p : Fin N → ℝ) (i : Fin n) :=
  p (Fin.castLE h i) / massTo p n

theorem measurable_restrictWeights (h : n ≤ N) : Measurable (restrictWeights h) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).div (massTo_measurable n)

theorem massTo_restrict_eq (h : n ≤ N) (p : Fin N → ℝ) {k : ℕ} (hk : k ≤ n) :
    massTo (restrictWeights h p) k = massTo p k / massTo p n := by
  have he : (∑ i : Fin n, if i.val < k then p (Fin.castLE h i) else 0) = massTo p k := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [massTo,Fin.sum_univ_add]
    have hu (i : Fin m) : ¬ (Fin.natAdd n i).val < k := by simp;omega
    simp only [ite_eq_right (hu _),Finset.sum_const_zero,add_zero]
    rfl
  rw [← he,Finset.sum_div,massTo]
  exact Finset.sum_congr rfl fun i _ => by unfold restrictWeights;split_ifs <;> simp

end NonparametricBayes.KieferCoupling
