/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BitSelection

/-! # Two-model schedules for the printed selection criteria
GV (2017), pp. 300–302, Theorem 10.25 and Corollary 10.26.
Give the point mass and the alternative sphere equal initial
weights. Assign either order of the two rates to these models.
The same hierarchy can also have a parametric oracle radius.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes.BitModel

attribute [local instance] isProbabilityMeasure_alternativePrior isProbabilityMeasure_prior
    isMarkovKernel_observations

def rootRate (n : ℕ) := (√(n:ℝ))⁻¹

theorem sq_rootRate_eq_one {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*(rootRate n)^2 = 1 := by
  rw [rootRate,inv_pow,sq_sqrt (Nat.cast_nonneg _),mul_inv_cancel₀ (by positivity)]

theorem tendsto_rootRate : Tendsto rootRate atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem model_ball_conditions {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (ht : Tendsto r atTop (𝓝 0)) (hi : ∀ᶠ n in atTop, 1 ≤ n*(r n)^2) :
    (∀ᶠ n in atTop, ∀ s ≥ r n, ∀ T : Set ℕ, T = {0} ∨ T = ({0} : Set ℕ)ᶜ →
      ∃ F : Finset ℕ, (F.card:ℝ) ≤ exp (n*(r n)^2) ∧
        (∀ i ∈ F, i ∈ T ∧ loss i ≤ 2*s) ∧
        StrictNet {i | i ∈ T ∧ loss i ≤ 2*s} metric (s/3) F) ∧
    (∀ n, (Measure.dirac (0:ℕ)) (witness (r n)) = 1) ∧
    (∀ M : ℝ, ∀ᶠ n in atTop, alternativePrior n {i | loss i ≤ M*r n} = 0) ∧
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      ∀ᶠ n in atTop, ∀ i : ℕ, i ≠ 0 → u n*r n < loss i := by
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [hr,hi] with n hn hinfo
    intro s hs T hT
    obtain ⟨F,hf,hc,hnet⟩ := exists_model_entropy (hn.trans_le hs) T hT
    have hp : (F.card:ℝ) ≤ 1 := by exact_mod_cast hf
    exact ⟨F,hp.trans (one_le_exp_iff.mpr (by linarith)),hc,hnet⟩
  · intro n
    exact Measure.dirac_apply_of_mem (truth_mem _)
  · intro M
    exact eventually_measure_alternativePrior_eq_zero (u := fun n => M*r n)
        (by simpa using ht.const_mul M)
  have ht' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht,hr⟩
  refine ⟨fun n => (r n)⁻¹/4, (tendsto_inv_nhdsGT_zero.comp ht').atTop_div_const
    (by norm_num),?_⟩
  filter_upwards [hr] with n hn i hi
  cases i with
  | zero => exact (hi rfl).elim
  | succ i =>
    rw [loss_succ,div_mul_eq_mul_div,inv_mul_cancel₀ hn.ne']
    norm_num

theorem inv_div_mul_lt_loss {r : ℝ} (hr : 0 < r) {i : ℕ} (hi : i ≠ 0) :
    r⁻¹/4*r < loss i := by
  cases i with
  | zero => exact (hi rfl).elim
  | succ j => rw [loss_succ,div_mul_eq_mul_div,inv_mul_cancel₀ hr.ne'];norm_num

theorem two_model_cost_le (n : ℕ) {r : ℝ} (hr : 1 ≤ (n:ℝ)*r^2) :
    √1 + √1 ≤ exp (n*r^2) ∧ ∀ (S : Set ℕ) (s : ℝ),
      alternativePrior n S ≤ Measure.dirac (0:ℕ) (witness r) *
        ENNReal.ofReal (exp ((1/32)*s^2*(n*r^2))) := by
  constructor
  · rw [sqrt_one]
    linarith [add_one_le_exp ((n:ℝ)*r^2)]
  intro S s
  rw [Measure.dirac_apply_of_mem (truth_mem _),one_mul]
  exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr (one_le_exp_iff.mpr (by positivity)))

theorem slow_fast_rates :
    Tendsto (fun n => 2*radius n) atTop (𝓝 0) ∧
    Tendsto radius atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => n*(radius n)^2) atTop atTop ∧
    ∀ᶠ n in atTop, 0 < radius n ∧ radius n < 2*radius n ∧
      1 ≤ n*(radius n)^2 ∧ 1 ≤ n*(2*radius n)^2 := by
  refine ⟨by simpa using tendsto_radius.const_mul 2,tendsto_radius,tendsto_sq_radius,?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_sq_radius.eventually (eventually_ge_atTop 1)]
    with n hn hi
  have hr : 0 < radius n := by unfold radius;positivity
  exact ⟨hr,by linarith,hi,by linarith⟩

theorem model_selection_failure {R : ∀ n : ℕ, Kernel (Fin n → Point) ℕ}
    [∀ n, IsMarkovKernel (R n)] (hR : ∀ n, IsPosterior (prior n) (observations n) (R n)) :
    (∀ n, ENNReal.ofReal (1/4) ≤ ∫⁻ x, R n x ({0} : Set ℕ)ᶜ ∂sampleLaw base n) ∧
    (¬ OddsVanish atTop (sampleLaw base) R (fun _ => ({0} : Set ℕ)ᶜ)) ∧
    (¬ OddsDiverge atTop (sampleLaw base) R (fun _ => ({0} : Set ℕ))) :=
  ⟨fun n => le_posterior (hR n),(odds_failure R hR).2⟩

end NonparametricBayes.BitModel
