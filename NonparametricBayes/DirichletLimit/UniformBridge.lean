/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.ProcessCoupling

/-! # Conditional posterior tail bounds uniform over every real data row
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. A strict amount of slack accommodates the weak inequality at the supremum.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {α : Measure ℝ} [IsFiniteMeasure α]
    {K : UnitTime × ℝ≥0 → Ω → ℝ} {F : Generator Ω} {n : ℕ}

def deviation (K : UnitTime × ℝ≥0 → Ω → ℝ) (F : Generator Ω) (x : Fin n → ℝ) (ω : Ω) :=
  ⨆ t : ℝ, |√(n:ℝ)*(cdf (F n x ω) t - (empiricalCdf x t:ℝ)) -
    bridge K n (empiricalCdf x t) ω|

omit [MeasurableSpace Ω] in
theorem deviation_scale (hn : 0 < n) (x : Fin n → ℝ) (ω : Ω) (t : ℝ) :
    |√(n:ℝ)*(cdf (F n x ω) t - (empiricalCdf x t:ℝ)) - bridge K n (empiricalCdf x t) ω| =
      gap x (F n x ω) (slice K n ω) t / √(n:ℝ) := by
  have h : (n:ℝ)/√n = √n := by
    rw [div_eq_iff (by positivity : √(n:ℝ) ≠ 0),← sq,sq_sqrt (by positivity)]
  unfold gap
  conv_rhs => rhs; rw [← abs_of_pos (by positivity : 0 < √(n:ℝ))]
  rw [← abs_div]
  congr 1
  rw [sub_div,mul_div_right_comm,h,bridge,div_eq_inv_mul]
  rfl

theorem Approximates.tail (h : Approximates α P K F) (hn : 2 ≤ n)
    {y r : ℝ} (hy : 0 < y) (hr : price (α.real univ) n y / √n < r) :
    P {ω | ∃ x : Fin n → ℝ, r ≤ deviation K F x ω} ≤ ENNReal.ofReal (2*exp (-y)) := by
  have hn' : 0 < n := by omega
  refine (measure_mono ?_).trans ((h.2 n hn').2.2 y hy)
  rintro ω ⟨x,hx⟩
  by_contra h'
  apply (not_lt_of_ge hx)
  refine lt_of_le_of_lt (ciSup_le fun t => ?_) hr
  rw [deviation_scale hn' x ω t]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  exact le_of_not_gt fun ht => h' ⟨x,t,ht.le⟩

theorem Approximates.posterior (h : Approximates α P K F) (hn : 0 < n)
    (x : Fin n → ℝ) :
    ∃ Q : Measure Draw, ∃ _ : IsProbabilityMeasure Q,
      IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q ∧ MeasurePreserving (F n x) P Q := by
  have ht : (α + ∑ j, Measure.dirac (x j)) univ ≠ 0 := by
    simp [show n ≠ 0 by omega]
  obtain ⟨Q,hq⟩ := (existsUnique_dirichletProcess _ ht).exists
  exact ⟨Q,inferInstance,hq,(h.2 n hn).2.1 x _ hq⟩

end NonparametricBayes.KieferCoupling
