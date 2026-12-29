/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ThinPrior
public import NonparametricBayes.Divergence.LogWitness

/-! # The scale gap in the Gaussian mixture examples
GV (2017), Theorem 9.9, p. 241 and Proposition 9.14, pp. 246–247.
Every fixed logarithmic power is allowed. The comparison also
applies to the posterior lower-rate argument.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- The rate `n ^ (-a) * (log n) ^ t`. -/
def powerLogRate (a t : ℝ) (n : ℕ) := (n:ℝ)^(-a)*log (n:ℝ)^t

theorem powerLogRate_pos (a t : ℝ) : ∀ᶠ n in atTop, 0 < powerLogRate a t n := by
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl := log_pos hn'
  unfold powerLogRate
  positivity

theorem tendsto_powerLogRate_div_mixingRadius {a : ℝ} (ha : 1/1024 < a) (t : ℝ) :
    Tendsto (fun n => powerLogRate a t n/mixingRadius n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop t (sub_pos.mpr ha)).tendsto_div_nhds_zero
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  change log (n:ℝ)^t/(n:ℝ)^(a-1/1024) = _
  rw [powerLogRate,mixingRadius,show -(1:ℝ)/1024 = -(1/1024:ℝ) by ring,
    rpow_sub hn',rpow_neg hn'.le,rpow_neg hn'.le]
  field_simp

theorem eventually_powerLogRate_le_mixingRadius {a : ℝ} (ha : 1/1024 < a) (t A : ℝ) :
    ∀ᶠ n in atTop, A*powerLogRate a t n ≤ mixingRadius n := by
  have ht := (tendsto_powerLogRate_div_mixingRadius ha t).const_mul A
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (gt_mem_nhds zero_lt_one)] with n hn h
  have hm : 0 < mixingRadius n := by unfold mixingRadius; positivity
  rw [← mul_div_assoc,div_lt_iff₀ hm,one_mul] at h
  exact h.le

theorem tendsto_powerLogRate {a : ℝ} (ha : 1/1024 < a) (t : ℝ) :
    Tendsto (powerLogRate a t) atTop (𝓝 0) := by
  have he := tendsto_mixtureThreshold.comp tendsto_mixingCut
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    ((powerLogRate_pos a t).mono fun _ h => h.le) ?_
  filter_upwards [eventually_powerLogRate_le_mixingRadius ha t 1,eventually_ge_atTop 1] with n hn
      hn'
  rw [one_mul] at hn
  exact hn.trans_eq (mixingRadius_eq hn').symm

theorem eventually_exp_quadratic_gap_lt {a : ℝ} (ha : 1/1024 < a) (t : ℝ)
    {B C : ℝ} (hb : 0 < B) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, B*exp (-((n:ℝ)^2)/2) < exp (-(C*n*powerLogRate a t n^2)) := by
  have h := (tendsto_powerLogRate ha t).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at h
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (eventually_gt_atTop (4*C)),ht.eventually (eventually_gt_atTop (4*B+1))]
    with n hn h₁ h₂
  conv_lhs => lhs;rw [← exp_log hb]
  rw [← exp_add,exp_lt_exp]
  have h₃ := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ C*n by positivity)
  nlinarith [log_le_sub_one_of_pos hb,mul_nonneg (sub_nonneg.mpr h₁.le)
    (Nat.cast_nonneg n : (0:ℝ) ≤ n),sq_nonneg ((n:ℝ)-1)]

theorem InPriorBall.sqrt_toReal_hellingerSq_le {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {k ε : ℝ} (h : InPriorBall P Q k ε) :
    √(hellingerSq P Q).toReal ≤ ε := by
  have hk : kl P Q < ENNReal.ofReal (ε^2) := h.2.elim (fun u => u.2) (fun u => u.2.1)
  exact sqrt_le_iff.mpr ⟨h.1.le,(ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((hellingerSq_le_kl P Q).trans hk.le)).trans_eq (ENNReal.toReal_ofReal (sq_nonneg _))⟩

end NonparametricBayes
