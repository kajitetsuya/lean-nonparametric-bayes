/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.CoordinateNorm
public import NonparametricBayes.Mixture.FrechetTaylor

/-! # Mixed derivative moments and tensor norms
GV (2017), (9.9)–(9.10), p. 241. A word of length j records
the j coordinate directions supplied to the derivative tensor.
The hypothesis tests all ordered words at each positive order.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real
open scoped ContDiff
namespace NonparametricBayes

variable {I X : Type*} [Fintype I] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {p L : X → ℝ} {m : ℕ} {c γ β : ℝ}

def mixedEntry (b : OrthonormalBasis I ℝ X) (p : X → ℝ) {j : ℕ}
    (w : Fin j → I) (x : X) := iteratedFDeriv ℝ j p x (fun i => b (w i))

theorem mixed_top_growth (b : OrthonormalBasis I ℝ X)
    (h : ∀ w : Fin m → I, ∀ x, 0 < p x → ∀ y,
      |mixedEntry b p w (x+y)-mixedEntry b p w x| ≤ L x*exp (c*‖y‖^2)*‖y‖^γ) :
    TopGrowth p (fun x => Fintype.card (Fin m → I)*L x) m γ c := by
  intro x hx y
  refine (multilinear_coordinate_le b _).trans ?_
  have he := Finset.sum_le_sum (s := Finset.univ) fun w _ => h w x hx y
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he.trans_eq (by ring)

variable [MeasurableSpace X] [BorelSpace X]

theorem integrable_norm_iteratedFDeriv_real (b : OrthonormalBasis I ℝ X) {q : ℝ} (hq : 0 < q)
    (hp : ContDiff ℝ m p) (hn : ∀ x, 0 ≤ p x)
    {μ : Measure X} {j : ℕ} (hj : j ≤ m)
    (h : ∀ w : Fin j → I,
      Integrable (fun x => (|mixedEntry b p w x|/p x)^q) μ) :
    Integrable (fun x => (‖iteratedFDeriv ℝ j p x‖/p x)^q) μ := by
  classical
  have hi := (integrable_finsetSum Finset.univ fun w _ => h w).const_mul
    ((Fintype.card (Fin j → I):ℝ)^q)
  have hc : Continuous (fun x => iteratedFDeriv ℝ j p x) :=
    hp.continuous_iteratedFDeriv (by exact_mod_cast hj)
  have hm : Measurable (fun x => (‖iteratedFDeriv ℝ j p x‖/p x)^q) := by
    exact (hc.norm.measurable.div hp.continuous.measurable).pow_const q
  apply hi.mono' hm.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  have hx := hn x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have he := div_le_div_of_nonneg_right (multilinear_coordinate_le b (iteratedFDeriv ℝ j p x)) hx
  rw [Finset.sum_div] at he
  exact (rpow_le_rpow (by positivity) he hq.le).trans
    (power_sum_le (fun _ => div_nonneg (abs_nonneg _) hx) hq)

theorem mixed_taylor_moments (b : OrthonormalBasis I ℝ X) {μ : Measure X}
    (hp : ContDiff ℝ m p) (hn : ∀ x, 0 ≤ p x) (hb : 0 < β)
    (hL : Measurable L) (hl : ∀ x, 0 ≤ L x)
    (hi : Integrable (fun x => (L x/p x)^2) (profileLaw μ p))
    (h : ∀ j : Fin m, ∀ w : Fin (j.val+1) → I, Integrable
      (fun x => (|mixedEntry b p w x|/p x)^(2*β/(j.val+1:ℝ))) (profileLaw μ p)) :
    TaylorMoments μ p (fun x => Fintype.card (Fin m → I)*L x) m (derivativeSize p m) β := by
  refine ⟨measurable_const.mul hL,fun x => mul_nonneg (Nat.cast_nonneg _) (hl x),?_,?_⟩
  · refine (hi.const_mul ((Fintype.card (Fin m → I):ℝ)^2)).congr (ae_of_all _ fun x => ?_)
    ring
  intro j
  have hc : Continuous (fun x => iteratedFDeriv ℝ (j.val+1) p x) :=
    hp.continuous_iteratedFDeriv (by exact_mod_cast (show j.val+1 ≤ m from j.isLt))
  exact ⟨hc.norm.measurable,fun x => norm_nonneg _,
    integrable_norm_iteratedFDeriv_real b (by positivity) hp hn j.isLt (h j)⟩

end NonparametricBayes
