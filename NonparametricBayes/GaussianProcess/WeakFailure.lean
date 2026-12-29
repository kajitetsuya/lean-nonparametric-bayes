/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.TinyWeights
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Failure of inlier contraction without a positive lower curvature
Castillo, Egels, Lazzarini, and Szabó, arXiv:2611.11582v1, Theorem 2. Two constant regression functions and an arbitrary
design suffice, with the identity adversary. The posterior lower
bound holds for every data vector, including clean Gaussian data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RobustRegression

open scoped Topology

/-- The two constant regression functions, zero and one. -/
def alternative {X : Type*} (θ : Bool) (_ : X) : ℝ := if θ then 1 else 0
def coin := (uniformOn univ : Measure Bool)

theorem isProbabilityMeasure_coin : IsProbabilityMeasure coin := by unfold coin;infer_instance
attribute [local instance] isProbabilityMeasure_coin

theorem measure_coin_singleton_eq (θ : Bool) : coin {θ} = 1/2 := by
  rw [coin,uniformOn_univ,Measure.count_singleton,Fintype.card_bool,Nat.cast_ofNat]

variable {X : Type*} {n : ℕ}

theorem eventually_price_le_measure_coin {W : ℕ → Set Bool} (hw : ∀ n, false ∈ W n) :
    ∀ᶠ n : ℕ in atTop, price (n*(witnessRadius n)^2) ≤ coin (W n) := by
  filter_upwards [tendsto_sq_witnessRadius.eventually (eventually_ge_atTop 1)] with n hn
  refine (price_le hn).trans (le_trans ?_ (measure_mono (singleton_subset_iff.mpr (hw n))))
  rw [measure_coin_singleton_eq,price,exp_neg]
  have ht : (exp 1)⁻¹ ≤ 1/2 := by
    rw [one_div];exact (inv_le_inv₀ (exp_pos _) (by norm_num)).mpr exp_one_gt_two.le
  exact (ENNReal.ofReal_le_ofReal ht).trans_eq (by rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num)];norm_num)

theorem price_le_lossWeight (y : Fin n → X × ℝ) (θ : Bool) :
    price 1 ≤ lossWeight (energy (weakWeight n) alternative y) θ := by
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  refine le_trans (b := ∑ _i : Fin n, -variation n) ?_ (Finset.sum_le_sum fun i _ => ?_)
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith [variation_le_one n]
  let z := (y i).2
  have hu := weak_bounds n z
  have hh : (alternative θ (y i).1-z)^2 ≤ 2*(1+z^2) := by
    cases θ <;> simp only [alternative,Bool.false_eq_true,ite_false,ite_true] <;>
      nlinarith [sq_nonneg z,sq_nonneg (1+z)]
  change -variation n ≤ -(weakWeight n z*(alternative θ (y i).1-z)^2/2)
  linarith [mul_le_mul_of_nonneg_left hh hu.1.1.le,hu.1.2,hu.2]

/-- The posterior on the two constant functions under the weakly curved loss. -/
def weakUpdate (y : Fin n → X × ℝ) :=
  weightedUpdate coin (lossWeight (energy (weakWeight n) alternative y)) coin

theorem le_weak (y : Fin n → X × ℝ) :
    price 1 * (1/2) ≤ weakUpdate y {true} := by
  let w := lossWeight (energy (weakWeight n) alternative y)
  have h₁ : (∫⁻ θ, w θ ∂coin) ≤ 1 := by
    refine le_trans (b := ∫⁻ _θ, (1:ℝ≥0∞) ∂coin) (lintegral_mono fun θ => ?_) (by rw [lintegral_one,measure_univ])
    exact ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr
      (Finset.sum_nonpos fun i _ => penalty_nonpos (weak_bounds n (y i).2).1.1.le _ _))
  have hh : price 1*(1/2) ≤ ∫⁻ θ in {true}, w θ ∂coin := by
    rw [← measure_coin_singleton_eq true,← setLIntegral_const]
    exact lintegral_mono (price_le_lossWeight y)
  refine hh.trans ?_
  rw [← evidence_mul_update_eq (F := coin) (measurableSet_singleton true)
    (h₁.trans_lt ENNReal.one_lt_top)]
  exact mul_le_of_le_one_left' h₁

theorem inlierSum_eq (x : Fin n → X × ℝ) :
    inlierSum (fun _ => 0) alternative x ∅ true = n := by
  simp [inlierSum,alternative]

theorem inlier_contraction_counterexample (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → X × ℝ,
      price 1*(1/2) ≤ weakUpdate x
        {θ | n*M*((witnessRadius n)^2+(variation n*window n)^2) ≤
          inlierSum (fun _ => 0) alternative x ∅ θ} := by
  have h := weak_vanishing.2.2.const_mul M
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with n hn
  intro x
  refine (le_weak x).trans (measure_mono (singleton_subset_iff.mpr ?_))
  simp only [mem_ofPred_eq,inlierSum_eq]
  linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]

end NonparametricBayes.RobustRegression
