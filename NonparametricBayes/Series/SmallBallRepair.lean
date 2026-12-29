/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SmallBallObstruction
public import NonparametricBayes.PolyaTree.TreeCutoff

/-! # A usable coefficient condition for finite series
GV (2017), Lemma 10.20 and (10.25), pp. 290–291. The
small-ball cost can include j log j. In particular it is
enough to bound the probability of one sup-norm cube inside
the desired Euclidean ball. No uniformity over centers enters.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Finset
open scoped ENNReal
namespace NonparametricBayes

def seriesCube {j : ℕ} (x : Fin j → ℝ) (s : ℝ) :=
  {y : Fin j → ℝ | ∀ i, |y i-x i| ≤ s}

theorem measurableSet_seriesCube {j : ℕ} (x : Fin j → ℝ) (s : ℝ) :
    MeasurableSet (seriesCube x s) := by
  rw [seriesCube,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le
    (continuous_abs.measurable.comp ((measurable_pi_apply i).sub measurable_const))
    measurable_const

theorem seriesCube_subset_ball {j : ℕ} (hj : 0 < j) (x : Fin j → ℝ) (r : ℝ) :
    seriesCube x (r/√(j:ℝ)) ⊆ seriesBall x r := by
  intro y hy
  change (∑ i, (y i-x i)^2) ≤ r^2
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  calc
    _ ≤ ∑ _i : Fin j, (r/√(j:ℝ))^2 :=
      sum_le_sum fun i _ => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
    _ = r^2 := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,sq_sqrt hp.le,
        mul_div_cancel₀ _ hp.ne']

theorem ofReal_le_measure_seriesBall {j : ℕ} (hj : 0 < j) {x : Fin j → ℝ}
    {P : Measure (Fin j → ℝ)} {r C : ℝ} (hr : 0 < r)
    (h : ENNReal.ofReal (exp (-C*j*(-log (r/√(j:ℝ))))) ≤ P (seriesCube x (r/√(j:ℝ)))) :
    ENNReal.ofReal (exp (-C*j*(log j/2-log r))) ≤ P (seriesBall x r) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [log_div hr.ne' (sqrt_pos.mpr hp).ne',log_sqrt hp.le,neg_sub] at h
  exact h.trans (measure_mono (seriesCube_subset_ball hj _ _))

theorem ofReal_exp_neg_le_measure_seriesBall {j : ℕ} (hj : 0 < j) {x : Fin j → ℝ}
    {P : Measure (Fin j → ℝ)} {ε k C : ℝ} (hε : 0 < ε)
    (h : ENNReal.ofReal (exp (-C*j*(-log (ε/(j:ℝ)^k/√(j:ℝ))))) ≤
      P (seriesCube x (ε/(j:ℝ)^k/√(j:ℝ)))) :
    ENNReal.ofReal (exp (-C*j*((k+1/2)*log j-log ε))) ≤ P (seriesBall x (ε/(j:ℝ)^k)) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast hj
  have ht := ofReal_le_measure_seriesBall hj (by positivity : 0 < ε/(j:ℝ)^k) h
  rw [log_div hε.ne' (by positivity : (j:ℝ)^k ≠ 0),log_rpow hp] at ht
  rw [show (k+1/2)*log j-log ε = log j/2-(log ε-k*log j) by ring]
  exact ht

end NonparametricBayes
