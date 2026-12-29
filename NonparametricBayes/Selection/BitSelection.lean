/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BitFailure
public import NonparametricBayes.Selection.OddsLimits

/-! # Two disjoint component models with inconsistent odds
GV (2017), Theorem 10.25 and Corollary 10.26, pp. 301–302.
The bit construction also has a two-model interpretation with
equal prior weights. The alternatives are separated by a fixed
distance, whatever positive rates are assigned to the labels.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes.BitModel

attribute [local instance] isMarkovKernel_observations isProbabilityMeasure_prior
    isProbabilityMeasure_law

def alternativePrior (n : ℕ) :=
  ((2:ℝ≥0∞)^n)⁻¹ • ∑ i ∈ columns n, Measure.dirac (i+1)

theorem prior_models_eq (n : ℕ) :
    prior n = ENNReal.ofReal (1/2) • Measure.dirac 0 +
      ENNReal.ofReal (1/2) • alternativePrior n := by
  rw [prior,smul_add,alternativePrior]

theorem isProbabilityMeasure_alternativePrior (n : ℕ) :
    IsProbabilityMeasure (alternativePrior n) := by
  constructor
  rw [alternativePrior,smul_apply,smul_eq_mul,sum_apply]
  simp only [measure_univ]
  exact columns_sum n

theorem measure_alternativePrior_singleton_eq_zero (n : ℕ) : alternativePrior n {0} = 0 := by
  rw [alternativePrior,smul_apply,smul_eq_mul,
    sum_apply]
  simp

theorem eventually_measure_alternativePrior_eq_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    ∀ᶠ n in atTop, alternativePrior n {i | loss i ≤ u n} = 0 := by
  filter_upwards [hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn
  refine measure_mono_null ?_ (measure_alternativePrior_singleton_eq_zero n)
  intro i hi
  cases i with
  | zero => rfl
  | succ j => exact ((loss_succ j).symm.trans_lt (lt_of_le_of_lt hi hn)).false.elim

theorem exists_model_entropy {s : ℝ} (hs : 0 < s) (T : Set ℕ)
    (ht : T = {0} ∨ T = ({0} : Set ℕ)ᶜ) :
    ∃ F : Finset ℕ, F.card ≤ 1 ∧ (∀ i ∈ F, i ∈ T ∧ loss i ≤ 2*s) ∧
      StrictNet {i | i ∈ T ∧ loss i ≤ 2*s} metric (s/3) F := by
  rcases ht with rfl|rfl
  · refine ⟨{0},by simp,?_,?_⟩
    · simp [loss_zero,hs.le]
    rintro i ⟨hi,_⟩
    rw [mem_singleton_iff] at hi
    subst i
    exact ⟨0,by simp,((radialVariation_eq_zero_iff _ _ _).mpr rfl).trans_lt (by positivity)⟩
  by_cases he : 1/2 ≤ 2*s
  · refine ⟨{1},by simp,?_,?_⟩
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst i
      exact ⟨by simp,(loss_succ 0).trans_le he⟩
    rintro i ⟨hi,_⟩
    cases i with
    | zero => exact (hi (mem_singleton _)).elim
    | succ j => exact ⟨1,by simp,(radialVariation_le_one_div 0 j).trans_lt (by linarith)⟩
  refine ⟨∅,by simp,by simp,?_⟩
  rintro i ⟨hi,hj⟩
  cases i with
  | zero => exact (hi (mem_singleton _)).elim
  | succ j => exact (he ((loss_succ j).symm.trans_le hj)).elim

theorem odds_failure (R : ∀ n : ℕ, Kernel (Fin n → Point) ℕ) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (observations n) (R n)) :
    ¬ Rejects atTop (sampleLaw base) R (fun _ => ({0} : Set ℕ)ᶜ) ∧
    ¬ OddsVanish atTop (sampleLaw base) R (fun _ => ({0} : Set ℕ)ᶜ) ∧
    ¬ OddsDiverge atTop (sampleLaw base) R (fun _ => ({0} : Set ℕ)) := by
  have he : ¬ Rejects atTop (sampleLaw base) R (fun _ => ({0} : Set ℕ)ᶜ) := by
    intro h
    exact (show 0 < ENNReal.ofReal (1/4) by positivity).not_ge
      (ge_of_tendsto h.tendsto_mean (.of_forall fun n => le_posterior (hR n)))
  exact ⟨he,fun h => he ((oddsVanish_iff (fun _ => (measurableSet_singleton _).compl)).mp h),
    fun h => he ((oddsDiverge_iff (fun _ => measurableSet_singleton _)).mp h)⟩

end NonparametricBayes.BitModel
