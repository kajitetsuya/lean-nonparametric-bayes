/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SequenceRisk

/-! # Weighted projection bias versus posterior spread
GV (2017), Theorem 9.21, p. 257. A finite set of active
coordinates, a nonzero prior center, and an arbitrary weight on
each squared coefficient are allowed. Only a lower bound on the
active prior variances is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem shrinkage_mem_Icc_zero_and_shrinkVariance_le {v : ℝ≥0} (hv : v ≠ 0) (w : ℝ≥0) :
    shrinkage w v ∈ Icc (0:ℝ) 1 ∧ (shrinkVariance w v:ℝ) ≤ v := by
  have h : 0 < (w:ℝ)+v := by positivity
  unfold shrinkage shrinkVariance
  push_cast
  refine ⟨⟨by positivity,(div_le_iff₀ h).mpr ?_⟩,(div_le_iff₀ h).mpr ?_⟩
  · simp
  nlinarith [sq_nonneg (v:ℝ)]

theorem shrinkage_bias_le {v w : ℝ≥0} (hv : v ≠ 0) {b : ℝ}
    (hb : (v:ℝ) ≤ w*b) :
    (1 - shrinkage w v)^2 ≤ b := by
  have h := (shrinkage_mem_Icc_zero_and_shrinkVariance_le hv w).1
  have hp : 0 < (v:ℝ) := by positivity
  have hw : 0 < (w:ℝ) := lt_of_le_of_ne (NNReal.coe_nonneg _) (by
    intro he
    rw [← he,zero_mul] at hb
    exact hp.not_ge hb)
  have hh : 0 ≤ b := (pos_of_mul_pos_right (hp.trans_le hb) hw.le).le
  have ht : 1 - shrinkage w v ≤ b := by
    unfold shrinkage
    rw [sub_le_comm,le_div_iff₀ (by positivity : 0 < (w:ℝ)+v)]
    nlinarith
  nlinarith [h.1,h.2]

theorem coordinateRisk_le (m t : ℝ) {w v : ℝ≥0} (hv : v ≠ 0)
    {b : ℝ} (hb : (v:ℝ) ≤ w*b) :
    coordinateRisk m t w v ≤ b*(m-t)^2 + 2*(v:ℝ) := by
  have hu := mul_le_mul_of_nonneg_right (shrinkage_bias_le hv hb) (sq_nonneg (m-t))
  obtain ⟨⟨hl,hh⟩,hs⟩ := shrinkage_mem_Icc_zero_and_shrinkVariance_le hv w
  have hq := mul_le_mul_of_nonneg_right (show shrinkage w v ^2 ≤ 1 by nlinarith)
    (NNReal.coe_nonneg v)
  rw [coordinateRisk,mul_pow]
  linarith

variable {ι : Type*} [Countable ι]

theorem sequence_projection_le (I : Finset ι) (m t : ι → ℝ) (w : ι → ℝ≥0)
    {v : ℝ≥0} (hv : v ≠ 0) {b : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ i ∈ I, (v:ℝ) ≤ w i * (B*b i))
    (hout : ∀ i ∉ I, w i = 0 ∧ 1 ≤ B*b i) :
    (∫⁻ y, ∫⁻ x, sequenceLoss t x ∂sequencePosterior m w (fun _ => v) y
      ∂sequenceLaw t (fun _ => v)) ≤
      ENNReal.ofReal B * (∑' i, ENNReal.ofReal (b i * (m i-t i)^2)) +
      ENNReal.ofReal (2*I.card*(v:ℝ)) := by
  classical
  let s := fun i => if i ∈ I then ENNReal.ofReal (2*(v:ℝ)) else 0
  have hs : ∑' i, s i = ENNReal.ofReal (2*I.card*(v:ℝ)) := by
    rw [tsum_eq_sum (s := I) (fun i hi => by simp [s,hi])]
    simp only [s,Finset.sum_ite_mem,Finset.inter_self,Finset.sum_const,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    ring_nf
  rw [lintegral_sequenceLaw_eq,← hs,← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun i => ?_
  rw [← ENNReal.ofReal_mul hB,← mul_assoc]
  by_cases hi : i ∈ I
  · rw [show s i = ENNReal.ofReal (2*(v:ℝ)) from ite_eq_left hi]
    exact (ENNReal.ofReal_le_ofReal (coordinateRisk_le _ _ hv (hlo i hi))).trans
      ENNReal.ofReal_add_le
  obtain ⟨he,hu⟩ := hout i hi
  rw [he,show s i = 0 from ite_eq_right hi,add_zero]
  apply ENNReal.ofReal_le_ofReal
  simp only [coordinateRisk,shrinkage,shrinkVariance,NNReal.coe_zero,zero_div,zero_mul,sub_zero,
    one_mul,zero_pow (by decide : 2 ≠ 0),add_zero]
  exact le_mul_of_one_le_left (sq_nonneg _) hu

end NonparametricBayes
