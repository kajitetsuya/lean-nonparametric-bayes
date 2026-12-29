/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.BasisFailure
public import Mathlib.Probability.UniformOn

/-! # A finite restriction on universal concentration constants
Rosa, arXiv:2512.20503v1, Theorems 2 and 3, pp. 12–13. With one feature whose square is
zero or two equiprobably, one nonzero entry in each block of five
already gives a useful lower bound on failure.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

abbrev Slots := Fin 20 × Fin 5
abbrev Picks := Fin 20 → Fin 5
abbrev Bits := Slots → Bool

def pattern (p : Picks) : Bits := fun ij => decide (ij.2 = p ij.1)
def rare (x : Bits) := (∑ i, if x i then (2:ℝ) else 0) < 50

theorem pattern_injective : Function.Injective pattern := by
  intro p q h
  funext i
  have he := congrFun h (i,p i)
  simpa [pattern] using he.symm

theorem pattern_rare (p : Picks) : rare (pattern p) := by
  unfold rare
  rw [Fintype.sum_prod_type]
  have hh (i : Fin 20) : (∑ j : Fin 5, if pattern p (i,j) then (2:ℝ) else 0) = 2 := by
    simp [pattern]
  simp_rw [hh]
  norm_num

def fair : Measure Bits := Measure.pi (fun _ : Slots => (uniformOn univ : Measure Bool))

theorem measureReal_fair_eq (x : Bits) : fair.real {x} = (1/2:ℝ)^100 := by
  have h : ({x} : Set Bits) = Set.pi univ (fun i => {x i}) := by
    ext y
    simp [Set.mem_pi,funext_iff]
  rw [h,measureReal_def,fair,Measure.pi_pi]
  have he (i : Slots) : (uniformOn univ : Measure Bool) {x i} = (2:ℝ≥0∞)⁻¹ := by
    rw [uniformOn_univ,Measure.count_singleton,Fintype.card_bool,Nat.cast_ofNat,one_div]
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,one_div]

theorem pow_le_measureReal_fair : 5^20*(1/2:ℝ)^100 ≤ fair.real {x | rare x} := by
  let D := Finset.univ.image pattern
  have hc : D.card = 5^20 := by
    rw [Finset.card_image_of_injective _ pattern_injective,Finset.card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have hd : Set.PairwiseDisjoint (D : Set Bits) (fun x => ({x} : Set Bits)) :=
    fun _ _ _ _ h => Set.disjoint_singleton.mpr h
  have hs : (⋃ x ∈ D, ({x} : Set Bits)) ⊆ {x | rare x} := by
    intro x hx
    obtain ⟨_,hy,rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hy
    exact pattern_rare p
  have : IsProbabilityMeasure fair := by unfold fair;infer_instance
  refine le_trans ?_ (measureReal_mono hs)
  rw [measureReal_def,measure_biUnion_finset hd (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [← measureReal_def,measureReal_fair_eq,Finset.sum_const,nsmul_eq_mul,hc,Nat.cast_pow,
    Nat.cast_ofNat]
  exact le_rfl

theorem constant_cap_lt {c : ℝ}
    (h : fair.real {x | rare x} ≤ exp (1-c*100/2)) : c < 0.8 := by
  by_contra! hc
  have he : exp (1-c*100/2) ≤ (exp 1 ^ (39:ℕ))⁻¹ := by
    rw [← exp_natCast_mul,← exp_neg,exp_le_exp]
    push_cast
    linarith
  have hh := pow_le_measureReal_fair.trans (h.trans he)
  rw [← one_div (exp 1 ^ (39:ℕ)),le_div_iff₀ (by positivity)] at hh
  have hu := pow_le_pow_left₀ (by norm_num : 0 ≤ (2.7:ℝ))
    (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 39
  have ht := mul_le_mul_of_nonneg_left hu (by norm_num : 0 ≤ 5^20*(1/2:ℝ)^100)
  exact (show ¬ 5^20*(1/2:ℝ)^100*2.7^39 ≤ 1 by norm_num) (ht.trans hh)

end NonparametricBayes.UnseenBasis
