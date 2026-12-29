/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ResidualRate

/-! # The endpoint obstruction persists for arbitrarily high moments
GV (2017), (8.19) and Theorem 8.20, p. 207. A growing sequence of
information budgets can be indexed by the fourth root of the sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
namespace NonparametricBayes.ResidualExample
open NonparametricBayes.Hellinger

theorem exists_moment_witness_all (t : ℝ≥0) {k : ℝ} (hk : 0 ≤ k) :
    ∀ θ ∈ ({false} : Set Bool), ∃ h : FiniteKL trueLaw (experiment t θ),
      (kl trueLaw (experiment t θ)).toReal ≤ info t ∧
      centeredLogMoment trueLaw (experiment t θ) k h ≤
        ENNReal.ofReal ((Real.sqrt (info t))^k) := by
  intro θ hθ
  rw [mem_singleton_iff.mp hθ]
  obtain ⟨h,hk',_⟩ := exists_toReal_kl_eq_info t
  change ∃ h : FiniteKL trueLaw (alternative t), _ ∧ _
  refine ⟨h,hk'.le,?_⟩
  change centeredLogMoment trueLaw (alternative t) k h ≤ _
  have h0 := llr_trueLaw_eq t trueLaw_zero (alternative_zero t)
  have h1 := llr_trueLaw_eq t trueLaw_one (alternative_one t)
  simp only [centeredLogMoment,hk']
  generalize llr trueLaw (alternative t) = f at h0 h1 ⊢
  rw [trueLaw,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac,lintegral_dirac,h0,h1,smul_eq_mul,smul_eq_mul]
  rw [show info t+t-info t = (t:ℝ) by ring,show info t-t-info t = -(t:ℝ) by ring,
    abs_neg,abs_of_nonneg t.coe_nonneg,← add_mul,
    ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),add_halves,
    ENNReal.ofReal_one,one_mul]
  have hh : (t:ℝ) ≤ Real.sqrt (info t) :=
    (Real.le_sqrt t.coe_nonneg (by unfold info; positivity)).mpr
      (le_add_of_nonneg_right t.coe_nonneg)
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow t.coe_nonneg hh hk)

def fourthRoot (n : ℕ) : ℝ≥0 := ⟨Real.sqrt (Real.sqrt n), Real.sqrt_nonneg _⟩

theorem fourthRoot_tendsto : Tendsto (fun n => (fourthRoot n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- Both the prior condition and the failure of the asserted rate hold
for the canonical posterior and for all other versions. -/
theorem endpoint_obstruction (k : ℝ) (hk : 1 < k) :
    let v := fun n => info (fourthRoot n)
    let w := fun n => ENNReal.ofReal (Real.exp (-(fourthRoot n:ℝ)/2))
    Tendsto v atTop atTop ∧ Tendsto w atTop (𝓝 0) ∧
    (∀ n, 0 < prior (fourthRoot n) {false} ∧ prior (fourthRoot n) {true} ≤
      ENNReal.ofReal (Real.exp (-(2*v n))) * prior (fourthRoot n) {false} * w n) ∧
    (∀ n, ∀ θ ∈ ({false} : Set Bool), ∃ h : FiniteKL trueLaw (experiment (fourthRoot n) θ),
      (kl trueLaw (experiment (fourthRoot n) θ)).toReal ≤ v n ∧
      centeredLogMoment trueLaw (experiment (fourthRoot n) θ) k h ≤
        ENNReal.ofReal ((Real.sqrt (v n))^k)) ∧
    ∀ (R : ℕ → Kernel (Fin 3) Bool) [∀ n, IsMarkovKernel (R n)],
      (∀ n, IsPosterior (prior (fourthRoot n)) (experiment (fourthRoot n)) (R n)) →
      ¬ MLE.OPStar trueLaw (fun n x => R n x {true}) (fun n => Real.exp (-(v n))) := by
  intro v w
  have ht := ratio_slack_tendsto fourthRoot_tendsto
  exact ⟨ht.2,ht.1,fun n => prior_ratio_bound (fourthRoot n),
      fun n => exists_moment_witness_all (fourthRoot n) (by linarith),
    fun R hR hr => not_oPStar_trueLaw fourthRoot_tendsto hr⟩

end NonparametricBayes.ResidualExample
