/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.StrongScales
public import NonparametricBayes.Dirichlet.ProcessCovariance
public import NonparametricBayes.DirichletLimit.SortedBootstrap

/-! # Exact posterior mean and the centering penalty
GV (2017), Theorem 12.5, pp. 366–367, The base can have any finite mass, including zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {α : Measure ℝ} [IsFiniteMeasure α] {n : ℕ} {x : Fin n → ℝ}

def posteriorMean (α : Measure ℝ) (x : Fin n → ℝ) (t : ℝ) :=
  (α.real (Iic t)+n*(empiricalCdf x t:ℝ))/(α.real univ+n)

theorem measureReal_sum_eq_empiricalCdf (hn : 0 < n) (x : Fin n → ℝ) (t : ℝ) :
    (∑ j, Measure.dirac (x j)).real (Iic t) = n*(empiricalCdf x t:ℝ) := by
  rw [empiricalCdf_eq,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),measureReal_def,
    sum_apply,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [Measure.dirac_apply' _ measurableSet_Iic,indicator_apply,mem_Iic,Pi.one_apply,
    apply_ite ENNReal.toReal,ENNReal.toReal_one,ENNReal.toReal_zero]

theorem posteriorMean_eq {Q : Measure Draw} [IsProbabilityMeasure Q] (hn : 0 < n)
    (h : IsDirichletProcess (α+∑ j, Measure.dirac (x j)) Q) (t : ℝ) :
    (∫ z, cdf z t ∂Q) = posteriorMean α x t := by
  unfold cdf posteriorMean
  rw [h.mean_real_eq measurableSet_Iic,← measureReal_sum_eq_empiricalCdf hn]
  have he (s : Set ℝ) : (α+∑ j, Measure.dirac (x j)).real s =
      α.real s + (∑ j, Measure.dirac (x j)).real s := by
    rw [measureReal_def,add_apply,ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  rw [he,he]
  simp [measureReal_def]

theorem center_penalty_le (hn : 0 < n) (x : Fin n → ℝ) (t : ℝ) :
    √(n:ℝ)*|posteriorMean α x t-(empiricalCdf x t:ℝ)| ≤ α.real univ/√n := by
  let a := α.real univ
  let b := α.real (Iic t)
  let y : ℝ := empiricalCdf x t
  have h₀ : 0 ≤ a := measureReal_nonneg
  have h₁ : 0 ≤ b := measureReal_nonneg
  have h₂ : b ≤ a := measureReal_mono (subset_univ _)
  have hy : y ∈ Icc (0:ℝ) 1 := (empiricalCdf x t).property
  have hh : |b-a*y| ≤ a := abs_le.mpr ⟨by nlinarith [hy.2],by nlinarith [hy.1]⟩
  have he : posteriorMean α x t - y = (b-a*y)/(a+n) := by
    change (b+n*y)/(a+n)-y = _
    field_simp
    ring
  change √(n:ℝ)*|posteriorMean α x t-y| ≤ a/√n
  rw [he,abs_div,abs_of_pos (by positivity : 0 < a+n),← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,← sq,sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]

end NonparametricBayes.KieferCoupling
