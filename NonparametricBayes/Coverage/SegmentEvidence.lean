/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.UniformSegment
public import NonparametricBayes.Coverage.ExceptionalEvidence

/-! # Evidence of the ordinary part of a sieve model
Rousseau and Szabó, arXiv:1609.05067v4, Assumptions A1–A4, PDF pp. 8–9. Under the truth the likelihood of each ordinary point is constant across outcomes. Its evidence is bounded by splitting the uniform segment at a free threshold.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology

def ordinary (n s x : ℝ) := ENNReal.ofReal (exp (-(n*(s*x)^2)))

theorem ordinary_measurable (n s : ℝ) : Measurable (ordinary n s) := by
  unfold ordinary;fun_prop

theorem ordinary_le {n : ℝ} (hn : 0 ≤ n) (s x : ℝ) : ordinary n s x ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

theorem ordinary_tail_le {n s t : ℝ} (hn : 0 ≤ n) (hs : 1 ≤ s) (ht : 0 ≤ t)
    {x : ℝ} (hx : t ≤ x) : ordinary n s x ≤ ENNReal.ofReal (exp (-(n*t^2))) := by
  have hu := hx.trans (le_mul_of_one_le_left (ht.trans hx) hs)
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu 2) hn)))

theorem ordinary_evidence_le {n s t : ℝ} (hn : 0 ≤ n) (hs : 1 ≤ s) (ht : t ∈ Icc (0:ℝ) 1) :
    (∫⁻ x, ordinary n s x ∂openUniform) ≤
      ENNReal.ofReal t + ENNReal.ofReal (exp (-(n*t^2))) := by
  have : IsProbabilityMeasure openUniform := isProbabilityMeasure_openUniform
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := t))]
  refine add_le_add ?_ ?_
  · exact (setLIntegral_mono' measurableSet_Iic (fun x _ => ordinary_le hn s x)).trans_eq
      (by rw [setLIntegral_const,one_mul,measure_openUniform_Iic_eq ht.2])
  refine (setLIntegral_mono' measurableSet_Iic.compl
    (fun x hx => ordinary_tail_le hn hs ht.1 (x := x) (le_of_not_ge hx))).trans ?_
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right bot_le prob_le_one

theorem ordinary_rate_le {n s : ℝ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (∫⁻ x, ordinary n s x ∂openUniform) ≤ ENNReal.ofReal (2*n^(-(1/4):ℝ)) := by
  have hp := zero_lt_one.trans_le hn
  have ht := rpow_le_one_of_one_le_of_nonpos hn (by norm_num : -(1/4:ℝ) ≤ 0)
  have he : exp (-(n*(n^(-(1/4):ℝ))^2)) ≤ n^(-(1/4):ℝ) := by
    have hh := log_le_sub_one_of_pos (show 0 < n^(1/2:ℝ) by positivity)
    rw [log_rpow hp] at hh
    have hs' : n*(n^(-(1/4):ℝ))^2 = n^(1/2:ℝ) := by
      rw [← rpow_mul_natCast hp.le,mul_comm,← rpow_add_one hp.ne']
      norm_num
    rw [hs',rpow_def_of_pos hp (-(1/4):ℝ),exp_le_exp]
    linarith [log_nonneg hn]
  refine (ordinary_evidence_le (t := n^(-(1/4):ℝ)) hp.le hs ⟨by positivity,ht⟩).trans ?_
  rw [two_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal he)

end NonparametricBayes.SieveCoverage
