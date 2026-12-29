/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.LogRegion
public import NonparametricBayes.Divergence.RareMoment
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Failure of every linear Hellinger radius for k > 2
GV (2017), equation (8.8), p. 199. At a fixed truth with sufficiently
many small events there is a violating probability law at every sufficiently
small radius. The KL condition itself is satisfied.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X]

/-- Simultaneous strict Hellinger and KL bounds with failure of the
centered k-moment condition. The ratio in the premise of (8.8) is
bounded Q-almost everywhere and hence P-almost everywhere. -/
theorem priorBall_linear_radius_counterexample (P : Measure X) [IsProbabilityMeasure P]
    (hP : ∀ t ∈ Ioo (0:ℝ) 1, ∃ s : Set X, MeasurableSet s ∧ P.real s = t)
    {k c : ℝ} (hk : 2 < k) (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Q : ProbabilityMeasure X,
      P ≪ (Q : Measure X) ∧ (Q : Measure X) ≪ P ∧
      (∀ᵐ x ∂(Q : Measure X), P.rnDeriv (Q : Measure X) x ≤ 2) ∧
      hellingerSq P (Q : Measure X) < ENNReal.ofReal ((c*ε)^2) ∧
      kl P (Q : Measure X) < ENNReal.ofReal (ε^2) ∧
      ¬ InLogRegion P (Q : Measure X) k (ENNReal.ofReal (ε^2)) (ENNReal.ofReal (ε^k)) := by
  let a := min 1 (c^2)
  have ha : 0 < a := lt_min zero_lt_one (sq_pos_of_pos hc)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl' : Real.log 2 < 1 := by
    have ht := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
    linarith
  have h₁ : Tendsto (fun ε : ℝ => a*ε^2) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht.pow 2).const_mul a
  have h₂ : Tendsto (fun ε : ℝ => ε^(k-2)) (𝓝[>] 0) (𝓝 0) := by
    have hu := (Real.continuous_rpow_const (sub_nonneg.mpr hk.le)).continuousWithinAt
      (x := (0:ℝ)) (s := Ioi 0)
    simpa only [ContinuousWithinAt,Real.zero_rpow (sub_pos.mpr hk).ne'] using hu
  have hpos : 0 < (Real.log 2 / 2)^k * a := by positivity
  filter_upwards [self_mem_nhdsWithin, h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    h₂.eventually (gt_mem_nhds hpos)] with ε he ht hv
  have he' : 0 < ε := he
  have hδ : 0 < a*ε^2 := by positivity
  obtain ⟨s,hs,hm⟩ := hP (a*ε^2) ⟨hδ,by linarith⟩
  have hsmall : P.real s ≤ 1/2 := hm.trans_le ht.le
  have hp := isProbabilityMeasure_rareLaw hs hsmall
  have hf := rareLaw_finiteKL hs hsmall
  have hu : kl P (rareLaw P s) < ENNReal.ofReal (a*ε^2) := by
    rw [← ENNReal.ofReal_toReal hf.ne]
    apply (ENNReal.ofReal_lt_ofReal_iff hδ).mpr
    apply (rareLaw_kl_le hs hsmall).trans_lt
    rw [hm]
    exact mul_lt_of_lt_one_right hδ hl'
  refine ⟨⟨rareLaw P s,hp⟩, absolutelyContinuous_rareLaw hs hsmall,
      withDensity_absolutelyContinuous _ _,
    rareLaw_ratio_le hs hsmall, (hellingerSq_le_kl P (rareLaw P s)).trans_lt (hu.trans_le ?_),
    hu.trans_le ?_, ?_⟩
  · rw [mul_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ε))
  · exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
  rintro ⟨_,hfin,hv'⟩
  apply hv'.not_ge
  apply le_trans _ (ofReal_le_centeredLogMoment hs hsmall (by linarith : 0 < k))
  apply ENNReal.ofReal_le_ofReal
  rw [hm, ← mul_assoc]
  calc
    ε^k = ε^(k-2) * ε^2 := by rw [Real.rpow_sub he',Real.rpow_two,div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hv.le (sq_nonneg ε)

end NonparametricBayes
