/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ResidualPosterior
public import NonparametricBayes.Hellinger.MLE.Defs

/-! # Failure of the endpoint exponential residual rate
GV (2017), Theorem 8.20, p. 207. Here v = t² + t is the joint
information budget. The prior ratio is o(exp(−2v)), but on an atom
of fixed sampling probability the posterior divided by exp(−v)
is at least exp(t/2)/3, for every version.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.ResidualExample
open NonparametricBayes.Hellinger

theorem exists_moment_witness (t : ℝ≥0) :
    ∀ θ ∈ ({false} : Set Bool), ∃ h : FiniteKL trueLaw (experiment t θ),
      (kl trueLaw (experiment t θ)).toReal ≤ info t ∧
      centeredLogMoment trueLaw (experiment t θ) 2 h ≤
        ENNReal.ofReal ((Real.sqrt (info t))^(2:ℝ)) := by
  intro θ hθ
  rw [mem_singleton_iff.mp hθ]
  obtain ⟨h,hk,hv⟩ := exists_toReal_kl_eq_info t
  change ∃ h : FiniteKL trueLaw (alternative t), _ ∧ _
  refine ⟨h,hk.le,?_⟩
  rw [Real.rpow_two,Real.sq_sqrt (by unfold info; positivity)]
  exact hv.le.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right t.coe_nonneg))

theorem le_posterior (t : ℝ≥0) {R : Kernel (Fin 3) Bool} [IsMarkovKernel R]
    (hr : IsPosterior (prior t) (experiment t) R) :
    Real.exp ((t:ℝ)/2)/3 * Real.exp (-info t) ≤ (R 0 {true}).toReal := by
  have h0 := tiny_pos t
  have h1 : 0 < 1-tiny t := by linarith [tiny_le t]
  have h2 := price_pos (info t+t)
  have hp : 1 ≤ Real.exp (info t-t/2) :=
    Real.one_le_exp_iff.mpr (by unfold info; nlinarith [t.coe_nonneg])
  have he : price (info t + t) = tiny t * Real.exp (info t-t/2) := by
    unfold tiny price
    rw [div_mul_eq_mul_div,← Real.exp_add]
    congr 2
    ring
  rw [toReal_eq_tiny t hr,div_mul_eq_mul_div,← Real.exp_add,
    show (t:ℝ)/2 + -info t = -(info t-t/2) by ring,Real.exp_neg,
    inv_eq_one_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hp h0.le,
    mul_nonneg (sq_nonneg (tiny t)) (Real.exp_pos (info t-t/2)).le]

variable {t : ℕ → ℝ≥0}

theorem ratio_slack_tendsto (ht : Tendsto (fun n => (t n : ℝ)) atTop atTop) :
    Tendsto (fun n => ENNReal.ofReal (Real.exp (-(t n:ℝ)/2))) atTop (𝓝 0) ∧
      Tendsto (fun n => info (t n)) atTop atTop := by
  constructor
  · have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_div_const
      (by norm_num : (0:ℝ)<2))
    simpa [Function.comp_def,neg_div] using ENNReal.tendsto_ofReal hh
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_left (sq_nonneg _)) ht

theorem not_oPStar_trueLaw (ht : Tendsto (fun n => (t n : ℝ)) atTop atTop)
    {R : ℕ → Kernel (Fin 3) Bool} [∀ n, IsMarkovKernel (R n)]
    (hr : ∀ n, IsPosterior (prior (t n)) (experiment (t n)) (R n)) :
    ¬ MLE.OPStar trueLaw (fun n x => R n x {true}) (fun n => Real.exp (-info (t n))) := by
  intro h
  obtain ⟨K,hK,N,hN⟩ := h (1/4) (by norm_num)
  have hl := Real.tendsto_exp_atTop.comp (ht.atTop_div_const (by norm_num : (0:ℝ)<2))
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and
    (hl.eventually (eventually_gt_atTop (3*K)))).exists
  have h1 : K < Real.exp ((t n:ℝ)/2)/3 := by
    change 3*K < Real.exp ((t n:ℝ)/2) at he
    linarith
  have hp := (mul_lt_mul_of_pos_right h1 (Real.exp_pos (-info (t n)))).trans_le
    (le_posterior (t n) (hr n))
  have hz : ENNReal.ofReal (K*Real.exp (-info (t n))) < R n 0 {true} := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (R n 0) {true})]
    exact (ENNReal.ofReal_lt_ofReal_iff ((show 0 < K*Real.exp (-info (t n)) by positivity).trans hp)).mpr hp
  have hu : trueLaw {0} ≤ ENNReal.ofReal (1/4) :=
    le_trans (measure_mono (singleton_subset_iff.mpr hz)) (hN n hn)
  rw [trueLaw_zero] at hu
  exact (not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1/2)).mpr
    (by norm_num : (1:ℝ)/4 < 1/2))) hu

end NonparametricBayes.ResidualExample
