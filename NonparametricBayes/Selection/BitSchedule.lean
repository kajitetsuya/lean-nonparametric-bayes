/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BitPosterior
public import NonparametricBayes.Testing.Packing
public import NonparametricBayes.Contraction.Rates

/-! # Entropy, testing, and prior ratios for one adaptive model
GV (2017), Theorem 10.3 and (10.3)–(10.8), pp. 273–274.
The index set contains only the oracle with weight one.
There are no more complex indices. The model itself is fixed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes.BitModel
open NonparametricBayes.Hellinger

attribute [local instance] isProbabilityMeasure_prior isProbabilityMeasure_law
    isMarkovKernel_observations

def radius (n : ℕ) := (√(√(n:ℝ)))⁻¹

theorem tendsto_radius : Tendsto radius atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

theorem sq_radius_eq_sqrt {n : ℕ} (hn : 0 < n) : n*(radius n)^2 = √(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [radius,inv_pow,sq_sqrt (sqrt_nonneg _),← div_eq_mul_inv,
    div_eq_iff (by positivity),mul_self_sqrt hp.le]

theorem tendsto_sq_radius : Tendsto (fun n : ℕ => n*(radius n)^2) atTop atTop := by
  refine (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (sq_radius_eq_sqrt hn).symm

def metric (i j : ℕ) := radialVariation base (law i) (law j)

theorem exists_internal_entropy {v : ℝ} (hv : 1 ≤ v) {s : ℝ} (hs : 0 < s) :
    ∃ F : Finset ℕ, (F.card:ℝ) ≤ exp v ∧ (∀ i ∈ F, loss i ≤ 2*s) ∧
      StrictNet {i | loss i ≤ 2*s} metric (s/3) F := by
  have ht : 2 ≤ exp v := by linarith [add_one_le_exp v]
  have he : metric 0 0 = 0 := (radialVariation_eq_zero_iff _ _ _).mpr rfl
  by_cases h : 1/2 ≤ 2*s
  · refine ⟨{0,1},by simpa using ht,?_,?_⟩
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · rw [loss_zero];positivity
      exact (loss_succ 0).trans_le h
    intro i _
    cases i with
    | zero => exact ⟨0,by simp,he.trans_lt (by positivity)⟩
    | succ i => exact ⟨1,by simp,(radialVariation_le_one_div 0 i).trans_lt (by linarith)⟩
  refine ⟨{0},by simp; linarith,?_,?_⟩
  · simp [loss_zero,hs.le]
  intro i hi
  cases i with
  | zero => exact ⟨0,by simp,he.trans_lt (by positivity)⟩
  | succ i => exact (h ((loss_succ i).symm.trans_le hi)).elim

def witness (r : ℝ) := {i : ℕ | FiniteKL base (law i) ∧
  (kl base (law i)).toReal ≤ r^2 ∧ logMoment base (law i) 2 ≤ ENNReal.ofReal (r^2)}

theorem truth_mem (r : ℝ) : 0 ∈ witness r := by
  unfold witness
  rw [mem_ofPred_eq,law_zero]
  have hf : FiniteKL base base := by simp [FiniteKL,kl,InformationTheory.klDiv_self]
  have he : (kl base base).toReal = 0 := by simp [kl,InformationTheory.klDiv_self]
  refine ⟨hf,by rw [he]; positivity,?_⟩
  have hz : logMoment base base 2 = 0 := by
    rw [logMoment,ite_eq_left Measure.AbsolutelyContinuous.rfl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [llr_self base] with x hx
    simp [hx]
  rw [hz]
  exact bot_le

theorem le_witness_mass (n : ℕ) : ENNReal.ofReal (1/2) ≤ prior n (witness (radius n)) :=
  (measure_prior_singleton_eq n).symm.trans_le
      (measure_mono (singleton_subset_iff.mpr (truth_mem _)))

theorem prior_ratio_le (n : ℕ) (i : ℝ) (S : Set ℕ) :
    prior n S ≤ prior n (witness (radius n)) *
      ENNReal.ofReal (2*exp ((1/32)*i^2*(n*(radius n)^2))) := by
  refine prob_le_one.trans (le_trans ?_ (mul_le_mul' (le_witness_mass n) le_rfl))
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  linarith [one_le_exp_iff.mpr (by positivity : 0 ≤ (1/32)*i^2*(n*(radius n)^2))]

end NonparametricBayes.BitModel
