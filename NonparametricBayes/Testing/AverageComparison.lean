/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.AverageHellinger
public import NonparametricBayes.Testing.ProductAffinity
public import NonparametricBayes.Divergence.Separation

/-! # Comparing joint and root-mean-square Hellinger distance
GV (2017), discussion preceding D.9, p. 540 and Lemma B.8(iii), p. 523.
The factor in the upper bound for squared joint distance is the
cardinality of the index set. Changing just one coordinate is sharp.
-/
@[expose] public section
open MeasureTheory Real Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)]

theorem coordinate_le_joint (j : ι) :
    (hellingerSq (P j) (Q j)).toReal ≤ (hellingerSq (Measure.pi P) (Measure.pi Q)).toReal := by
  classical
  have h : affinity (Measure.pi P) (Measure.pi Q) ≤ affinity (P j) (Q j) := by
    rw [affinity_pi_eq,← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    refine mul_le_of_le_one_right (affinity_nonneg _ _) ?_
    simpa using Finset.prod_le_prod₀ (s := Finset.univ.erase j)
      (f := fun i => affinity (P i) (Q i)) (g := fun _ => (1:ℝ))
      (fun _ _ => affinity_nonneg _ _) (fun _ _ => affinity_le_one _ _)
  unfold affinity at h
  linarith

theorem average_joint_bounds :
    averageHellinger P Q ^ 2 ≤ (hellingerSq (Measure.pi P) (Measure.pi Q)).toReal ∧
    (hellingerSq (Measure.pi P) (Measure.pi Q)).toReal ≤
      Fintype.card ι * averageHellinger P Q ^ 2 := by
  constructor
  · cases isEmpty_or_nonempty ι with
    | inl he => simp [averageHellinger]
    | inr hn =>
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι:ℝ))
      rw [card_mul_averageHellinger_sq]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => coordinate_le_joint P Q i)
  rw [card_mul_averageHellinger_sq]
  have h (i) : hellingerSq (P i) (Q i) ≠ ∞ :=
    ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _)
  have ht := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => h i)
    (hellingerSq_pi_le P Q)
  rwa [ENNReal.toReal_sum (fun i _ => h i)] at ht

theorem averageHellinger_sq_lt_of_single_coordinate (j : ι) (hj : P j ≠ Q j)
    (he : ∀ i, i ≠ j → P i = Q i) (hn : 1 < Fintype.card ι) :
    (hellingerSq (Measure.pi P) (Measure.pi Q)).toReal =
      Fintype.card ι * averageHellinger P Q ^ 2 ∧
    averageHellinger P Q ^ 2 < (hellingerSq (Measure.pi P) (Measure.pi Q)).toReal := by
  have hz (i) (hi : i ≠ j) : hellingerSq (P i) (Q i) = 0 := by
    rw [he i hi]
    exact le_antisymm ((hellingerSq_le_kl _ _).trans (InformationTheory.klDiv_self _).le) bot_le
  have hs := card_mul_averageHellinger_sq P Q
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [hz i hi];simp) (by simp)] at hs
  have hp : 0 < (hellingerSq (P j) (Q j)).toReal :=
    ENNReal.toReal_pos (fun h => hj (eq_of_hellingerSq_zero h))
      (ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _))
  have ha := coordinate_le_joint P Q j
  have hb := (average_joint_bounds P Q).2
  have hc : 1 < (Fintype.card ι:ℝ) := by exact_mod_cast hn
  have ht : 0 < averageHellinger P Q ^ 2 :=
    pos_of_mul_pos_right (hs.symm ▸ hp) (by positivity)
  exact ⟨le_antisymm hb (hs.le.trans ha), by nlinarith⟩

end NonparametricBayes
