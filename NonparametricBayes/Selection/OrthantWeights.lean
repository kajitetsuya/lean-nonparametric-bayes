/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.OrthantSeries
public import NonparametricBayes.GaussianProcess.NormalProduct

/-! # A label prior with small upper orthants and a heavy boundary atom
Han, arXiv:1704.07513v3, Assumption C, (2.6), PDF p. 7 and footnote 4, PDF p. 6.
The tail estimate holds even on the weak upper orthant for
any integer multiplier at least two.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

/-- The label that carries most of the prior mass in row `N`. -/
def heavy (N : ℕ) : Label := (2*N,0)

def budget (t : ℝ) := exp (-price t 0)*((1-exp (-t))⁻¹)^2

/-- The prior weight of a label: geometric weights, with all the remaining mass on the label
`heavy N`. -/
def weight (t : ℝ) (N : ℕ) (m : Label) :=
  exp (-price t m) + if m = heavy N then 1-budget t else 0

variable {t : ℝ}

theorem budget_le (ht : 2 ≤ t) : budget t ≤ 1/2 := by
  have hp : 4 ≤ price t 0 := by linarith [price_ge (by linarith : 0 ≤ t) (0 : Label)]
  have he : exp (-price t 0) ≤ 1/4 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (price t 0)])
  unfold budget
  exact (mul_le_mul_of_nonneg_left (geometric_factor_le ht) (exp_pos _).le).trans (by linarith)

theorem hasSum_weight (ht : 2 ≤ t) (N : ℕ) : HasSum (weight t N) 1 := by
  have hb : HasSum (fun k => exp (-price t k)) (budget t) := by
    simpa [budget] using hasSum_exp_neg_price ht (0 : Label)
  unfold weight
  simpa using hb.add (hasSum_ite_eq (heavy N) (1-budget t))

theorem le_weights (ht : 2 ≤ t) (N : ℕ) (m : Label) :
    exp (-2*price t m)/2 ≤ weight t N m := by
  have hp := price_ge (by linarith : 0 ≤ t) m
  have hl : exp (-2*price t m) ≤ exp (-price t m) := exp_le_exp.mpr (by linarith)
  unfold weight
  split <;> linarith [budget_le ht,exp_pos (-price t m)]

theorem heavy_weight (ht : 2 ≤ t) (N : ℕ) :
    1/2 ≤ weight t N (heavy N) ∧ weight t N (heavy N) ≤ 1 := by
  constructor
  · rw [weight,ite_eq_left rfl]
    linarith [budget_le ht,exp_pos (-price t (heavy N))]
  exact hasSum_le (f := fun m => if m = heavy N then weight t N (heavy N) else 0)
    (by
      intro m
      split
      · next he => rw [he]
      exact le_trans (by positivity) (le_weights ht N m))
    (hasSum_ite_eq _ _) (hasSum_weight ht N)

theorem weights_tail_le (ht : 2 ≤ t) (N : ℕ) (m : Label) {h : ℕ} (hh : 2 ≤ h) :
    (∑' k : Label, weight t N (dilate h m+k)) ≤ 2*exp (-price t m) := by
  have ha (k : Label) : dilate h m+k ≠ heavy N := by
    intro e
    have he := congrArg Prod.snd e
    have hs : 2 ≤ (m.2+1)*h := by nlinarith
    simp only [dilate,Prod.snd_add,heavy] at he
    omega
  simp_rw [weight,ite_eq_right (ha _),add_zero]
  rw [(hasSum_exp_neg_price ht _).tsum_eq,dilate_price_eq (by omega : 1 ≤ h)]
  rw [mul_comm 2]
  refine mul_le_mul (exp_le_exp.mpr ?_) (geometric_factor_le ht) (sq_nonneg _) (exp_pos _).le
  have hp : 0 ≤ price t m := by linarith [price_ge (by linarith : 0 ≤ t) m]
  have hu : (1:ℝ) ≤ h := by exact_mod_cast show 1 ≤ h by omega
  linarith [le_mul_of_one_le_left hp hu]

end NonparametricBayes.LatticeCounterexample
