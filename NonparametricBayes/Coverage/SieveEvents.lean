/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SieveGeometry

/-! # Two events sufficient for honest inflated balls
Rousseau and Szabó, arXiv:1609.05067v4, Theorems 1 and 2, PDF pp. 11–14. The lower bound on posterior radius is needed only for nearby centers. A distant center is handled by posterior concentration.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {d : X → X → ℝ} {x : X} {c : Y → X} {K : Kernel Y X} [IsMarkovKernel K]
    {r s L p : ℝ}

def outside (K : Kernel Y X) (d : X → X → ℝ) (x : X) (r : ℝ) (p : ℝ) :=
  {y | p ≤ (K y).real {z | r ≤ d z x}}

def crowded (K : Kernel Y X) (d : X → X → ℝ) (x : X) (c : Y → X) (r s p : ℝ) :=
  {y | d x (c y) < 2*r ∧ p ≤ (K y).real {z | d z (c y) ≤ s}}

theorem setOf_notMem_region_subset (hm : ∀ y, Measurable (fun z => d z (c y)))
    (hp : p ∈ Ioo (0:ℝ) 1)
    (hd : ∀ y z, d x (c y) ≤ d z x + d z (c y)) (hn : ∀ y, 0 ≤ d x (c y))
    (hl : 2 ≤ L) (hs : 2*r ≤ L*s) :
    {y | x ∉ region (K y) d (c y) p L} ⊆ outside K d x r p ∪ crowded K d x c r s p := by
  intro y hy
  by_cases hb : p ≤ (K y).real {z | r ≤ d z x}
  · exact Or.inl hb
  have he : d x (c y) < 2*r := lt_of_not_ge fun h =>
    hy (far_center_covers_mem_region (hm y) hp (hd y) hl h (hn y) (lt_of_not_ge hb))
  exact Or.inr ⟨he,le_of_not_gt fun h =>
    hy (sufficient_coverage (hm y) hp (by linarith) (he.le.trans hs) h)⟩

theorem missed_le (P : Measure Y)
    (hm : ∀ y, Measurable (fun z => d z (c y))) (hp : p ∈ Ioo (0:ℝ) 1)
    (hd : ∀ y z, d x (c y) ≤ d z x + d z (c y)) (hn : ∀ y, 0 ≤ d x (c y))
    (hl : 2 ≤ L) (hs : 2*r ≤ L*s) :
    P {y | x ∉ region (K y) d (c y) p L} ≤
      P (outside K d x r p) + P (crowded K d x c r s p) :=
  (measure_mono (setOf_notMem_region_subset hm hp hd hn hl hs)).trans (measure_union_le _ _)

theorem logarithmic_inflation_le {e C δ n : ℝ} (he : 0 ≤ e) (hc : 0 ≤ C)
    (hd : 0 < δ) (hn : 1 ≤ log n) :
    2 ≤ (2+2*C/δ)*√(log n) ∧
    2*(C*e) ≤ ((2+2*C/δ)*√(log n))*(δ*e/√(log n)) := by
  have hp := one_le_sqrt.mpr hn
  have ht := zero_lt_one.trans_le hp
  refine ⟨le_trans (le_add_of_nonneg_right (by positivity))
    (le_mul_of_one_le_right (by positivity) hp),?_⟩
  rw [mul_assoc,mul_div_cancel₀ _ ht.ne',add_mul,div_mul_eq_mul_div]
  have h₁ : 2*C*(δ*e)/δ = 2*(C*e) := by field_simp
  rw [h₁]
  exact le_add_of_nonneg_left (by positivity)

end NonparametricBayes.SieveCoverage
