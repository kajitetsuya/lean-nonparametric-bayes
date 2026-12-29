/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.WeightComparison
public import NonparametricBayes.Fractional.DensityPowerUpdate

/-! # Recentering at the retained truth for each realized attack
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorems 1 and 2. The attacker can change the input as well
as the response. Every regression value is in standard deviation
units. The input of the clean law is a covariate and an innovation.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

variable {X Θ : Type*} {n : ℕ}

def clean (s : X → ℝ) (x : X × ℝ) := (x.1,s x.1+x.2)
/-- The observed sample `y` agrees with the clean sample outside the set `J` of corrupted indices.
-/
def retained (s : X → ℝ) (x y : Fin n → X × ℝ) (J : Finset (Fin n)) :=
  ∀ i ∈ Jᶜ, y i = clean s (x i)

/-- The sum over the sample of the weighted Gaussian log-likelihood terms of the regression
function `q θ`. -/
def energy (w : ℝ → ℝ) (q : Θ → X → ℝ) (y : Fin n → X × ℝ) (θ : Θ) :=
  ∑ i, penalty (w (y i).2) (q θ (y i).1) (y i).2

def reference (w : ℝ → ℝ) (s : X → ℝ) (x : Fin n → X × ℝ) (J : Finset (Fin n)) :=
  ∑ i ∈ Jᶜ, penalty (w (clean s (x i)).2) (s (x i).1) (clean s (x i)).2

def adjusted (w : ℝ → ℝ) (q : Θ → X → ℝ) (s : X → ℝ)
    (x y : Fin n → X × ℝ) (J : Finset (Fin n)) (θ : Θ) :=
  energy w q y θ - reference w s x J

variable {w : ℝ → ℝ} {q : Θ → X → ℝ} {s : X → ℝ}
    {x y : Fin n → X × ℝ} {J : Finset (Fin n)}

theorem adjusted_eq (he : retained s x y J) (w : ℝ → ℝ) (q : Θ → X → ℝ) (θ : Θ) :
    adjusted w q s x y J θ =
      (∑ i ∈ J, penalty (w (y i).2) (q θ (y i).1) (y i).2) +
      ∑ i ∈ Jᶜ, score (w (s (x i).1+(x i).2)) (q θ (x i).1-s (x i).1) (x i).2 := by
  unfold adjusted energy reference
  rw [← Finset.sum_add_sum_compl J,add_sub_assoc,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [he i hi]
  simp only [clean,penalty_sub_penalty_eq_score,add_sub_cancel_left]

theorem bddAbove_range_adjusted (hw : ∀ y, 0 ≤ w y) :
    BddAbove (Set.range (adjusted w q s x y J)) := by
  refine ⟨-reference w s x J,?_⟩
  rintro _ ⟨θ,rfl⟩
  have h : energy w q y θ ≤ 0 := Finset.sum_nonpos fun _ _ => penalty_nonpos (hw _) _ _
  unfold adjusted;linarith

variable [MeasurableSpace Θ]

theorem adjusted_measurable (hq : ∀ z, Measurable (fun θ => q θ z)) :
    Measurable (adjusted w q s x y J) := by
  refine Measurable.sub ?_ measurable_const
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_const.mul (((hq _).sub measurable_const).pow_const 2)).div_const _).neg

theorem adjusted_update_eq (prior : Measure Θ) :
    weightedUpdate prior (lossWeight (adjusted w q s x y J)) prior =
      weightedUpdate prior (lossWeight (energy w q y)) prior := by
  have h : lossWeight (adjusted w q s x y J) =
      fun θ => price (reference w s x J)*lossWeight (energy w q y) θ := by
    funext θ
    rw [lossWeight,adjusted,price,lossWeight,← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add,sub_eq_add_neg,add_comm]
  rw [h]
  exact weightedUpdate_scale _ _ _ ⟨price_positive _,ENNReal.ofReal_lt_top⟩

end NonparametricBayes.RobustRegression
