/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.BootstrapIntegral

/-! # A lower bound on posterior weight from an overlap moment
Han, arXiv:1704.07513v3, Theorem 2.3, PDF pp. 7–8. For any alternative likelihood L,
the pointwise minorant (5L−L²)/9 gives an expectation bound
with equality for p = 1/2 on {0,2} if zero is admitted by extension.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes

def binaryWeight (p y : ℝ) := p*y / (1-p+p*y)

theorem binaryWeight_bounds {p y : ℝ} (hp : 1/2 ≤ p) (hu : p ≤ 1) (hy : 0 < y) :
    0 ≤ binaryWeight p y ∧ binaryWeight p y ≤ 1 ∧
    5*y-y^2 ≤ 9*binaryWeight p y := by
  have hp' : 0 < p := by linarith
  have he : 0 < 1-p+p*y := by linarith [mul_pos hp' hy]
  refine ⟨div_nonneg (by positivity) he.le,(div_le_one he).mpr (by linarith),?_⟩
  have hh : y/(1+y) ≤ binaryWeight p y := by
    rw [binaryWeight,div_le_div_iff₀ (by positivity) he]
    nlinarith [mul_le_mul_of_nonneg_right hp hy.le]
  have h : (5*y-y^2)/9 ≤ y/(1+y) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg hy.le (sq_nonneg (y-2))]
  linarith

theorem overlap_floor {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {L : X → ℝ} {p : ℝ} (hp : 1/2 ≤ p) (hu : p ≤ 1)
    (hy : ∀ x, 0 < L x) (hi : Integrable L P)
    (hm : (∫ x, L x ∂P) = 1) (hs : Integrable (fun x => L x^2) P)
    (hb : (∫ x, L x^2 ∂P) ≤ 2) :
    Integrable (fun x => binaryWeight p (L x)) P ∧
    1/3 ≤ ∫ x, binaryWeight p (L x) ∂P := by
  have he (x) := binaryWeight_bounds hp hu (hy x)
  have hi' : Integrable (fun x => binaryWeight p (L x)) P := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun x => ?_)
    · have h := hi.aemeasurable
      exact ((aemeasurable_const.mul h).div
        (aemeasurable_const.add (aemeasurable_const.mul h))).aestronglyMeasurable
    rw [Real.norm_of_nonneg (he x).1]
    exact (he x).2.1
  refine ⟨hi',?_⟩
  have h := integral_mono ((hi.const_mul 5).sub hs) (hi'.const_mul 9) (fun x => (he x).2.2)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hi.const_mul 5) hs,integral_const_mul,integral_const_mul,hm] at h
  linarith

end NonparametricBayes
