/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.AverageHellinger
public import NonparametricBayes.Divergence.RootNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Hellinger geometry for external product nets
GV (2017), (8.25)–(8.27), pp. 208–209. A separate finite reference
is constructed for each triple. No domination of the entire class is needed.
-/
@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem hellinger_triangle {X : Type*} [MeasurableSpace X] (P Q R : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    √(hellingerSq P R).toReal ≤ √(hellingerSq P Q).toReal + √(hellingerSq Q R).toReal := by
  let M := P+Q+R
  have hp : P ≪ M := (Measure.AbsolutelyContinuous.rfl.add_right Q).add_right R
  have hq : Q ≪ M := (Measure.AbsolutelyContinuous.rfl.add_right' P).add_right R
  have hr : R ≪ M := Measure.AbsolutelyContinuous.rfl.add_right' (P+Q)
  let f := fun (A : Measure X) x => √(A.rnDeriv M x).toReal
  have h : hellingerSq P R ^ (1/2:ℝ) ≤
      hellingerSq P Q ^ (1/2:ℝ) + hellingerSq Q R ^ (1/2:ℝ) := by
    rw [← eLpNorm_eq_hellingerSq_rpow hp hr,← eLpNorm_eq_hellingerSq_rpow hp hq,
        ← eLpNorm_eq_hellingerSq_rpow hq hr]
    change eLpNorm (f P - f R) 2 M ≤ eLpNorm (f P - f Q) 2 M + eLpNorm (f Q - f R) 2 M
    rw [← sub_add_sub_cancel (f P) (f Q) (f R)]
    exact eLpNorm_add_le (by norm_num)
  have ht : ∀ A B : Measure X, IsProbabilityMeasure A → IsProbabilityMeasure B →
      hellingerSq A B ^ (1/2:ℝ) ≠ ∞ := by
    intro A B hA hB
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _))
  have ha := ht P Q inferInstance inferInstance
  have hb := ht Q R inferInstance inferInstance
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha,hb⟩) h
  rwa [ENNReal.toReal_add ha hb,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at he

theorem root_sum_triangle {ι : Type*} [Fintype ι] (x y z : ι → ℝ)
    (hn : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i + z i) :
    √(∑ i, x i ^ 2) ≤ √(∑ i, y i ^ 2) + √(∑ i, z i ^ 2) := by
  have he : ∑ i, x i ^ 2 ≤ ∑ i, (y i ^ 2 + 2*(y i*z i) + z i ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [pow_le_pow_left₀ (hn i) (h i) 2]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at he
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith [Real.sum_mul_le_sqrt_mul_sqrt Finset.univ y z]

theorem average_triangle {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P Q R : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    [∀ i, IsProbabilityMeasure (R i)] :
    averageHellinger P R ≤ averageHellinger P Q + averageHellinger Q R := by
  have h := root_sum_triangle _ _ _ (fun _ => Real.sqrt_nonneg _)
    (fun i => hellinger_triangle (P i) (Q i) (R i))
  simp only [Real.sq_sqrt ENNReal.toReal_nonneg] at h
  unfold averageHellinger
  rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),
    Real.sqrt_div (by positivity),← add_div]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

end NonparametricBayes
