/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.GammaDeviation
public import NonparametricBayes.Dirichlet.GammaSum
public import NonparametricBayes.PolyaTree.TreeMoments

/-! # Uniform exponential deviations of split probabilities
Castillo (2017), Theorem 1, p. 2078. The estimate is valid
for every finite alphabet, without lower bounds on individual
cell shapes or a restriction on their ratio.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
namespace NonparametricBayes

theorem fraction_deviation_lt {x y a A t : ℝ}
    (ha : a ∈ Icc (0:ℝ) A) (hA : 0 < A) (ht : 0 < t) (hu : t ≤ 1)
    (hx : |x-a| < A*(t/4)) (hy : |y-A| < A*(t/4)) :
    |x/y-a/A| < t := by
  have hy' : A/2 < y := by linarith [(abs_lt.mp hy).1,mul_le_mul_of_nonneg_left hu hA.le]
  have hp : 0 < y := by linarith
  have h₀ := div_nonneg ha.1 hA.le
  have h₁ : a/A ≤ 1 := (div_le_one hA).mpr ha.2
  rw [show x/y-a/A = ((x-a)-(a/A)*(y-A))/y by field_simp;ring,abs_div,
    abs_of_pos hp,div_lt_iff₀ hp]
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  rw [abs_mul,abs_of_nonneg h₀]
  linarith [mul_le_of_le_one_left (abs_nonneg (y-A)) h₁,mul_lt_mul_of_pos_left hy' ht]

variable {I : Type*} [Fintype I]

theorem measureReal_dirichletLaw_le_exp (a : I → ℝ≥0) (i : I) {t : ℝ}
    (hA : 0 < (∑ j, a j : ℝ≥0)) (ht : 0 < t) :
    (dirichletLaw a).real {p | t < |p i-(a i:ℝ)/(∑ j, a j : ℝ≥0)|} ≤
      4*exp (-((∑ j, a j : ℝ≥0):ℝ)*t^2/128) := by
  let A := ((∑ j, a j : ℝ≥0):ℝ)
  have hA' : 0 < A := by exact_mod_cast hA
  have ha : (a i:ℝ) ≤ A := by
    exact_mod_cast Finset.single_le_sum (f := a) (fun j _ => show (0:ℝ≥0) ≤ a j by positivity) (Finset.mem_univ i)
  by_cases hu : t ≤ 1
  · let P := fun j => gammaCell (a j)
    let B := fun b : ℝ => {x | A*(t/4) ≤ |x-b|}
    have hm (b : ℝ) : MeasurableSet (B b) := measurableSet_le measurable_const (by fun_prop)
    have he : MeasurableSet {p : I → ℝ | t < |p i-(a i:ℝ)/A|} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hr : t/4 ≤ 1 := by linarith
    have hi := measureReal_gammaCell_le (a i) ha (by positivity : 0 < t/4) hr
    have hs := measureReal_gammaCell_le (∑ j, a j) (le_refl A) (by positivity : 0 < t/4) hr
    have hf : Measurable (fun y : I → ℝ => ∑ j, y j) := by fun_prop
    have h₁ : (Measure.pi P).real ((fun y => y i) ⁻¹' B (a i)) ≤
        2*exp (-(A*(t/4)^2)/8) := by
      rw [measureReal_def,← Measure.map_apply (measurable_pi_apply i) (hm _),
        (measurePreserving_eval P i).map_eq]
      exact hi
    have h₂ : (Measure.pi P).real ((fun y => ∑ j, y j) ⁻¹' B A) ≤
        2*exp (-(A*(t/4)^2)/8) := by
      rw [measureReal_def,← Measure.map_apply hf (hm _),map_sum_eq_gammaCell a]
      exact hs
    rw [dirichletLaw,measureReal_def,Measure.map_apply measurable_proportions he]
    change (Measure.pi P).real (proportions ⁻¹' {p : I → ℝ | t < |p i-(a i:ℝ)/A|}) ≤ _
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add h₁ h₂).trans_eq ?_))
    · intro y hy
      by_contra h
      have hu' : |y i-(a i:ℝ)| < A*(t/4) := lt_of_not_ge fun hz => h (Or.inl hz)
      have hv : |(∑ j, y j)-A| < A*(t/4) := lt_of_not_ge fun hz => h (Or.inr hz)
      exact (fraction_deviation_lt ⟨(a i).coe_nonneg,ha⟩ hA' ht hu hu' hv).not_ge
        (show t < |proportions y i-(a i:ℝ)/A| from hy).le
    change _ = 4*exp (-A*t^2/128)
    rw [show -(A*(t/4)^2)/8 = -A*t^2/128 by ring]
    ring
  have hv : ∃ j, 0 < a j := by
    by_contra! h
    have he (j) : a j = 0 := nonpos_iff_eq_zero.mp (h j)
    simp [he] at hA
  have hz : dirichletLaw a {p | t < |p i-(a i:ℝ)/A|} = 0 := by
    suffices h : ∀ᵐ p ∂dirichletLaw a, ¬t < |p i-(a i:ℝ)/A| by
      rw [ae_iff] at h
      simpa only [not_not] using h
    filter_upwards [dirichletLaw_onFace hv] with p hp
    have h₁ := (Finset.single_le_sum (f := p) (fun j _ => (hp.2 j).1)
      (Finset.mem_univ i)).trans_eq hp.1
    have h₂ : (a i:ℝ)/A ≤ 1 := (div_le_one hA').mpr ha
    have h₃ : 0 ≤ (a i:ℝ)/A := by positivity
    exact not_lt_of_ge (abs_le.mpr ⟨by linarith [(hp.2 i).1],by linarith⟩)
  rw [measureReal_def,hz,ENNReal.toReal_zero]
  positivity

end NonparametricBayes
