/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ScaleWitness
public import NonparametricBayes.GaussianProcess.GaussianRisk

/-! # Regression rates for arbitrary priors on fitted values
Jeong and Ročková, arXiv:2008.06620v5, Theorem 2, PDF pp. 26–27. The sufficient conditions pay for
the actual prior mass and actual testing entropy. The parameter
can include tree structure, heights, and nuisance variables with
arbitrary dependence. No positive lower bound on the design density
or minimum count per leaf is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open Hellinger
attribute [local instance] isProbabilityMeasure_fixedRegressionLaw

variable {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} {prior : Measure Θ} [IsProbabilityMeasure prior]
    {K : Kernel Θ (Fin n → ℝ)} [IsMarkovKernel K]
    {R : Kernel (Fin n → ℝ) Θ} [IsMarkovKernel R]
    {S W A : Set Θ} {s a b T : ℝ}

theorem lintegral_fixedRegressionLaw_le_quadraticError (hR : IsPosterior prior K R) (m : Fin n → ℝ)
    (q : Θ → Fin n → ℝ) (v : Θ → ℝ) (ha : 0 < a) (hs : s ∈ Icc a b) (ht : 0 < T)
    (hK : ∀ θ ∈ W ∪ S, K θ = fixedRegressionLaw (q θ) (v θ))
    (hv : ∀ θ ∈ W ∪ S, v θ ∈ Icc a b)
    (hW : MeasurableSet W) (hw : ENNReal.ofReal (exp (-T)) ≤ prior W)
    (hi : ∀ θ ∈ W, scaleCost a b*(designSum m (q θ)+n*(s-v θ)^2) ≤ T)
    (hu : prior Sᶜ ≤ ENNReal.ofReal (exp (-(4*T))))
    (hc : HasCells S (fun θ η => designSum (q θ) (q η)+4*n*(v θ-v η)^2)
      (a^2*T) (25*T))
    (hA : MeasurableSet A)
    (hd : ∀ θ ∈ A ∩ S, 1024*b^2*T ≤ designSum m (q θ) ∨ 1024*b^2*T ≤ n*(s-v θ)^2) :
    (∫⁻ y, R y A ∂fixedRegressionLaw m s) ≤ quadraticError T := by
  refine hR.individual_quadratic_le hA hW ht hw ?_ hu prob_le_one ?_
  · intro θ hθ
    have h := exists_regression_information m (q θ) ha hs (hv θ (.inl hθ)) (T := T)
    rw [Fintype.card_fin] at h
    unfold centeredLogMoment at h ⊢
    rw [hK θ (.inl hθ)]
    exact h (hi θ hθ)
  refine HasTestCover.testable (E := 32*T) (H := 25*T) ?_ (by linarith) (by linarith)
  refine hc.hasTestCover_min ?_
  intro θ hθ
  refine testable_regression_cell_test m (q θ) q v ha hs (hv θ (.inr hθ.2)) ht.le
    ?_ (fun η hη => hK η (.inr hη.1.2)) (fun η hη => hv η (.inr hη.1.2)) ?_
  · rw [Fintype.card_fin]
    exact hd θ hθ
  intro η hη
  rw [Fintype.card_fin]
  exact hη.2

theorem variance_separation {u w n : ℝ} (hn : 0 < n) (ht : 0 < T)
    (ha : 0 < a) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b) (_hw : 0 ≤ w)
    (hd : 32*b*(1+2*b)*√(T/n) ≤ √(w/n)+|s^2-u^2|) :
    1024*b^2*T ≤ w ∨ 1024*b^2*T ≤ n*(s-u)^2 := by
  have h := ha.trans_le (hs.1.trans hs.2)
  by_contra! he
  have hr : 0 < √(T/n) := sqrt_pos.mpr (by positivity)
  have h₁ : √(w/n) < 32*b*√(T/n) := by
    rw [sqrt_lt' (by positivity),mul_pow,sq_sqrt (by positivity),← mul_div_assoc,
      div_lt_div_iff_of_pos_right hn]
    linarith [he.1]
  have h₂ : |s-u| < 32*b*√(T/n) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs,mul_pow,sq_sqrt (by positivity),← mul_div_assoc,lt_div_iff₀ hn]
    linarith [he.2]
  rw [sq_sub_sq,abs_mul,abs_of_pos (by linarith [hs.1,hu.1] : 0 < s+u)] at hd
  linarith [mul_le_mul_of_nonneg_left (show s+u ≤ 2*b by linarith [hs.2,hu.2])
    (abs_nonneg (s-u)),mul_lt_mul_of_pos_right h₂ (by positivity : 0 < 2*b)]

end NonparametricBayes.RegressionTree
