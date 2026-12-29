/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.LiveMixture
public import NonparametricBayes.Selection.AtomicTilt
public import NonparametricBayes.Selection.OddsFloor

/-! # The posterior on the moving block
Han, arXiv:1704.07513v3, Equations (2.1) and (2.9)–(2.11), PDF pp. 5, 8.
All data have positive predictive likelihood. The posterior
is evaluated on signals, including observables of the signal.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

attribute [local instance] isProbabilityMeasure_shiftLaw

variable {N : ℕ} {n p : ℝ}

def like (n : ℝ) (x : Row N) (f : Signal) := exp (shiftScore (shift N n f) x)

/-- The posterior over signals in row `N`: zero and the live signals, reweighted by the
likelihood. -/
def posterior (p n : ℝ) (x : Row N) :=
  atomTilt (location N) (allocation N p) (like n x)

theorem like_nonneg (n : ℝ) (x : Row N) (f : Signal) : 0 ≤ like n x f := (exp_pos _).le

theorem like_eq_one (n : ℝ) (x : Row N) : like n x 0 = 1 := by
  simp [like,shift_eq_zero,shiftScore]

theorem posterior_measurable (N : ℕ) (n : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    Measurable (fun x : Row N => posterior p n x) :=
  atomTilt_measurable _ (allocation_nonneg _ hp hu) (fun f =>
    ((score_measurable N n).comp (show Measurable (fun x : Row N => (x,f)) from measurable_prodMk_right)).exp)

theorem evidence_eq (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℝ) (x : Row N) :
    (∫ f, like n x f ∂prior N p) = 1-p+p*average N n x := by
  rw [prior_integral N hp hu,like_eq_one,mul_one,average_eq]
  rfl

theorem isProbabilityMeasure_posterior (hN : 0 < N) (hp : 1/2 ≤ p) (hu : p ≤ 1)
    (n : ℝ) (x : Row N) : IsProbabilityMeasure (posterior p n x) := by
  have hp' : 0 < p := by linarith
  refine isProbabilityMeasure_atomTilt _ (allocation_nonneg _ hp'.le hu) (like_nonneg _ _) ?_
  change 0 < ∫ f, like n x f ∂prior N p
  rw [evidence_eq hp'.le hu]
  linarith [mul_pos hp' (average_pos (n := n) hN x)]

theorem bayes_rule_eq (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℝ) (x : Row N)
    {A : Set Signal} (ha : MeasurableSet A) :
    (posterior p n x).real A =
      (∫ f in A, like n x f ∂prior N p)/(∫ f, like n x f ∂prior N p) :=
  measureReal_atomTilt_eq _ (allocation_nonneg _ hp hu) (like_nonneg _ _) ha

theorem integral_posterior_eq_binaryWeight (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℝ) (x : Row N)
    {g : Signal → ℝ} (hz : g 0 = 0) (hl : ∀ i, g (live N i) = 1) :
    (∫ f, g f ∂posterior p n x) = binaryWeight p (average N n x) := by
  have he : (∫ f, g f ∂posterior p n x) =
      (∫ f, g f*like n x f ∂prior N p)/(∫ f, like n x f ∂prior N p) :=
    integral_atomTilt_eq _ (allocation_nonneg _ hp hu) (like_nonneg _ _) _
  rw [he,evidence_eq hp hu,prior_integral N hp hu,hz,zero_mul,mul_zero,zero_add,binaryWeight]
  simp only [hl,one_mul,average_eq]
  rfl

theorem measureReal_posterior_eq_binaryWeight (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℝ) (x : Row N)
    {A : Set Signal} (ha : MeasurableSet A) (hz : (0:Signal) ∉ A) (hl : ∀ i, live N i ∈ A) :
    (posterior p n x).real A = binaryWeight p (average N n x) := by
  rw [← integral_indicator_one ha]
  exact integral_posterior_eq_binaryWeight hp hu n x (indicator_of_notMem hz _) (fun i =>
    indicator_of_mem (hl i) _)

theorem average_floor (hN : 0 < N) (hn : 0 ≤ n) (he : exp n ≤ N)
    (hp : 1/2 ≤ p) (hu : p ≤ 1) :
    Integrable (fun x => binaryWeight p (average N n x)) (sample N n 0) ∧
    1/3 ≤ ∫ x, binaryWeight p (average N n x) ∂sample N n 0 := by
  rw [sample_eq_shiftLaw]
  exact overlap_floor hp hu (average_pos hN)
      (integrable_average_and_integral_shiftLaw_eq_one hN n).1
        (integrable_average_and_integral_shiftLaw_eq_one hN n).2
    (integrable_sq_average_and_integral_shiftLaw_eq hN hn).1 (second_le hN hn he)

end NonparametricBayes.LatticeCounterexample
