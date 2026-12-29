/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.EuclideanMass
public import Mathlib.Topology.Order.IntermediateValue

/-! # Implicit Gaussian contraction radii and uniform doubling
Nieman and Szabó, arXiv:2504.03321v1, equations (9) and (14),
PDF pp. 6–7. Prove existence, uniqueness, and comparison of
solutions on the positive half-line, for every positive sample
budget and every nonempty finite coordinate family.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace NonparametricBayes

def normalUnitCost := -log normalUnitMass

theorem normalUnitCost_pos : 0 < normalUnitCost :=
  neg_pos.mpr (log_neg normalUnitMass_mem_Ioo_zero.1 normalUnitMass_mem_Ioo_zero.2)

variable (J : Type*) [Fintype J] [Nonempty J]

theorem card_mul_normalUnitCost_le_neg {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    (Fintype.card J:ℝ)*normalUnitCost ≤ -log (euclideanMass J r) := by
  have h := log_le_log (euclideanMass_pos J hr) (euclideanMass_le_normalUnitMass_pow J hu)
  rw [log_pow] at h
  simpa only [normalUnitCost,mul_neg] using neg_le_neg h

theorem neg_log_euclideanMass_le {ξ r : ℝ} (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (hr : 0 < r) (hu : r ≤ 1) :
    -log (euclideanMass J (ξ*r)) ≤
      (1+(-log ξ)/normalUnitCost)*(-log (euclideanMass J r)) := by
  have he := log_le_log (mul_pos (pow_pos hξ.1 (Fintype.card J)) (euclideanMass_pos J hr))
    (pow_mul_euclideanMass_le_euclideanMass J hξ.1 hξ.2.le r)
  rw [log_mul (pow_pos hξ.1 _).ne' (euclideanMass_pos J hr).ne',log_pow] at he
  have hp := normalUnitCost_pos
  have hh := mul_le_mul_of_nonneg_left (card_mul_normalUnitCost_le_neg J hr hu)
    (div_nonneg (neg_nonneg.mpr (log_nonpos hξ.1.le hξ.2.le)) hp.le)
  rw [← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hp.ne'] at hh
  linarith

def BallEquation (K n ε : ℝ) :=
  0 < ε ∧ euclideanMass J (K*ε) = exp (-(n*ε^2))

omit [Nonempty J] in
theorem ballEquation_compare_le {K n ε r : ℝ} (hk : 0 < K) (hn : 0 < n)
    (h : BallEquation J K n ε) (hr : 0 < r)
    (hb : exp (-(n*r^2)) ≤ euclideanMass J (K*r)) : ε ≤ r := by
  by_contra! hh
  have he := hb.trans ((euclideanMass_mono J (mul_le_mul_of_nonneg_left hh.le hk.le)).trans_eq h.2)
  exact (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hh hr.le (by decide : 2 ≠ 0)) hn))).not_ge he

theorem existsUnique_ballEquation {K n : ℝ} (hk : 0 < K) (hn : 0 < n) :
    ∃! ε, BallEquation J K n ε := by
  have hp := normalUnitMass_mem_Ioo_zero
  have hu : normalUnitMass^Fintype.card J < 1 :=
    pow_lt_one₀ hp.1.le hp.2 Fintype.card_pos.ne'
  have h₀ : Tendsto (fun ε : ℝ => exp (-(n*ε^2))) (𝓝[>] 0) (𝓝 1) := by
    have ht : ContinuousWithinAt (fun ε : ℝ => exp (-(n*ε^2))) (Ioi 0) 0 :=
      (show Continuous (fun ε : ℝ => exp (-(n*ε^2))) by fun_prop).continuousWithinAt
    simpa [ContinuousWithinAt] using ht
  have h₁ : Tendsto (fun ε : ℝ => exp (-(n*ε^2))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hn)
  obtain ⟨a,ha,hak,ha'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (one_div_pos.mpr hk))).and
      (h₀.eventually (lt_mem_nhds hu)))).exists
  have hx := euclideanMass_pos J (mul_pos hk ha)
  obtain ⟨b,hab,hb⟩ := ((eventually_ge_atTop a).and (h₁.eventually (gt_mem_nhds hx))).exists
  have hc : ContinuousOn (fun x => euclideanMass J (K*x) - exp (-(n*x^2))) (Icc a b) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    exact (continuousOn_euclideanMass J).comp
      (continuous_const.mul continuous_id).continuousOn
      (fun x hx => mul_pos hk (ha.trans_le hx.1))
  have hs : euclideanMass J (K*a) ≤ exp (-(n*a^2)) := by
    exact (euclideanMass_le_normalUnitMass_pow J (by linarith [(lt_div_iff₀ hk).mp hak])).trans
        ha'.le
  have ht := hb.le.trans (euclideanMass_mono J (mul_le_mul_of_nonneg_left hab hk.le))
  obtain ⟨ε,hε,he⟩ := intermediate_value_Icc hab hc (show (0:ℝ) ∈ Icc _ _
    from ⟨sub_nonpos.mpr hs,sub_nonneg.mpr ht⟩)
  have hw : BallEquation J K n ε := ⟨ha.trans_le hε.1,sub_eq_zero.mp he⟩
  refine ⟨ε,hw,fun y hy => le_antisymm ?_ ?_⟩
  · exact ballEquation_compare_le J hk hn hy hw.1 hw.2.symm.le
  exact ballEquation_compare_le J hk hn hw hy.1 hy.2.symm.le

end NonparametricBayes
