/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveQuantile

/-! # Separate lower coverage and upper diameter conditions
Rousseau and Szabó, arXiv:1609.05067v4, Theorems 1 and 2, PDF pp. 11–14. A lower radius follows from a strict small-ball bound, and an upper radius follows from concentration and a center bound. Neither implication requires a model-selection argument.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {d : X → X → ℝ} {x c : X} {p L r b : ℝ}

/-- The ball around `c` whose radius is `L` times the `p`-quantile under `P` of the distance to
`c`. -/
def region (P : Measure X) (d : X → X → ℝ) (c : X) (p L : ℝ) :=
  {x | d x c ≤ L*radius P (fun z => d z c) p}

theorem sufficient_coverage (hm : Measurable (fun z => d z c)) (hp : p ∈ Ioo (0:ℝ) 1)
    (hl : 0 ≤ L) (hx : d x c ≤ L*r) (hr : P.real {z | d z c ≤ r} < p) :
    x ∈ region P d c p L :=
  hx.trans (mul_le_mul_of_nonneg_left (lt_lower_bound hm hp hr).le hl)

theorem radius_le_add (hm : Measurable (fun z => d z c)) (hp : p ∈ Ioo (0:ℝ) 1)
    (hd : ∀ z, d z c ≤ d z x + d x c)
    (hx : d x c ≤ b) (hr : p ≤ P.real {z | d z x ≤ r}) :
    radius P (fun z => d z c) p ≤ r+b := by
  rw [radius_le_iff hm hp]
  exact hr.trans (measureReal_mono fun z hz => (hd z).trans (add_le_add hz hx))

theorem diameter_control_le (hm : Measurable (fun z => d z c)) (hp : p ∈ Ioo (0:ℝ) 1)
    (hd : ∀ y z w, d y w ≤ d y z + d z w) (hs : ∀ z, d c z = d z c)
    (hx : d x c ≤ b) (hr : p ≤ P.real {z | d z x ≤ r}) :
    ∀ y ∈ region P d c p 1, ∀ z ∈ region P d c p 1, d y z ≤ 2*(r+b) := by
  have hu := radius_le_add hm hp (fun z => hd z x c) hx hr
  intro y hy z hz
  change d y c ≤ 1*radius P (fun t => d t c) p at hy
  change d z c ≤ 1*radius P (fun t => d t c) p at hz
  linarith only [hy,hz,hu,hd y c z,hs z]

theorem far_center_covers_mem_region (hm : Measurable (fun z => d z c)) (hp : p ∈ Ioo (0:ℝ) 1)
    (hd : ∀ z, d x c ≤ d z x + d z c) (hl : 2 ≤ L)
    (hx : 2*r ≤ d x c) (hx' : 0 ≤ d x c) (hr : P.real {z | r ≤ d z x} < p) :
    x ∈ region P d c p L := by
  have hh : P.real {z | d z c ≤ d x c/2} < p := by
    refine lt_of_le_of_lt (measureReal_mono ?_) hr
    intro z hz
    change d z c ≤ d x c/2 at hz
    change r ≤ d z x
    linarith [hd z]
  exact sufficient_coverage hm hp (by linarith) (by nlinarith) hh

end NonparametricBayes.SieveCoverage
