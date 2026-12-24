/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveGeometry

/-! # A set of high posterior mass forces exclusion or large diameter
Rousseau and Szabó, arXiv:1609.05067v4, Theorems 1 and 2, PDF pp. 11–14. The same posterior calculation supplies two different diagnostics, depending on the positions of the exceptional points.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X : Type*} [MeasurableSpace X] {Q : Measure X} [IsProbabilityMeasure Q]
    {E : Set X} {d : X → X → ℝ} {x y c : X} {a b p L : ℝ}

theorem exceptional_upper (hm : Measurable (fun z => d z c))
    (hp : p ∈ Ioo (0:ℝ) 1) (hQ : p ≤ Q.real E)
    (he : ∀ z ∈ E, d z c ≤ b) :
    radius Q (fun z => d z c) p ≤ b :=
  (radius_le hm hp b).mpr (hQ.trans (measureReal_mono (fun z hz => he z hz)))

theorem exceptional_lower (hm : Measurable (fun z => d z c))
    (hp : p ∈ Ioo (0:ℝ) 1) (hE : MeasurableSet E) (hQ : 1-p < Q.real E)
    (he : ∀ z ∈ E, a < d z c) :
    a < radius Q (fun z => d z c) p := by
  refine lower_bound hm hp ?_
  have hb : {z | d z c ≤ a} ⊆ Eᶜ := fun z hz h => (he z h).not_ge hz
  refine (measureReal_mono hb).trans_lt ?_
  rw [measureReal_compl hE,probReal_univ]
  linarith

theorem exceptional_miss (hm : Measurable (fun z => d z c))
    (hp : p ∈ Ioo (0:ℝ) 1) (hQ : p ≤ Q.real E)
    (he : ∀ z ∈ E, d z c ≤ b) (hl : 0 ≤ L) (hx : L*b < d x c) :
    x ∉ region Q d c p L :=
  fun h => hx.not_ge (le_trans h (mul_le_mul_of_nonneg_left
    (exceptional_upper hm hp hQ he) hl))

theorem exceptional_pair (hm : Measurable (fun z => d z c))
    (hp : p ∈ Ioo (0:ℝ) 1) (hE : MeasurableSet E)
    (hQ : 1-p < Q.real E) (he : ∀ z ∈ E, a < d z c)
    (hx : d x c ≤ a) (hy : d y c ≤ a) :
    x ∈ region Q d c p 1 ∧ y ∈ region Q d c p 1 := by
  have hr := exceptional_lower hm hp hE hQ he
  simp only [region,mem_ofPred_eq,one_mul]
  exact ⟨hx.trans hr.le,hy.trans hr.le⟩

end NonparametricBayes.SieveCoverage
