/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveEvents

/-! # An outer bound for excessive credible diameter
Rousseau and Szabó, arXiv:1609.05067v4, Theorem 2 and Corollary 1, PDF pp. 13–14. No measurability of an uncountable supremum is needed, and the center and posterior events are kept separate.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X Y : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {d : X → X → ℝ} {x : X} {c : Y → X} {K : Kernel Y X} [IsMarkovKernel K]
    {r b p : ℝ}

def excessive (K : Kernel Y X) (d : X → X → ℝ) (c : Y → X) (p D : ℝ) :=
  {y | ∃ z ∈ region (K y) d (c y) p 1, ∃ w ∈ region (K y) d (c y) p 1, D < d z w}

theorem le_concentration_ball {Q : Measure X} [IsProbabilityMeasure Q]
    (hm : Measurable (fun z => d z x))
    (ht : Q.real {z | r ≤ d z x} < 1-p) :
    p ≤ Q.real {z | d z x ≤ r} := by
  have he := measureReal_compl (μ := Q) (measurableSet_le hm (measurable_const (a := r)))
  rw [probReal_univ] at he
  have hu : Q.real {z | d z x ≤ r}ᶜ ≤ Q.real {z | r ≤ d z x} :=
    measureReal_mono fun z h => (lt_of_not_ge (show ¬d z x ≤ r from h)).le
  linarith

theorem measure_excessive_le (P : Measure Y) (hm : ∀ y, Measurable (fun z => d z (c y)))
    (ht : Measurable (fun z => d z x)) (hp : p ∈ Ioo (0:ℝ) 1)
    (hd : ∀ y z w, d y w ≤ d y z + d z w) (hs : ∀ y z, d y z = d z y)
    (r b : ℝ) :
    P (excessive K d c p (2*(r+b))) ≤ P {y | b < d x (c y)} + P (outside K d x r (1-p)) := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro y hy
  obtain ⟨z,hz,w,hw,hzw⟩ := hy
  by_cases hc : b < d x (c y)
  · exact Or.inl hc
  right
  change 1-p ≤ (K y).real {z | r ≤ d z x}
  refine le_of_not_gt fun h => hzw.not_ge ?_
  exact diameter_control_le (hm y) hp hd (hs _) (le_of_not_gt hc)
    (le_concentration_ball ht h) z hz w hw

end NonparametricBayes.SieveCoverage
