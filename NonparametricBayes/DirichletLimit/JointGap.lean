/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.DeltaMethodMeasurable
import NonparametricBayes.DirichletLimit.TestTails

/-! # Joint conditional cover gaps
GV (2017), Theorem 12.2, pp. 364–365. Compare the empirical-process
library's actual cover and minorant on the joint data and simulation
space, allowing inequalities off a single joint null set.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes.OuterTest
open BridgeLimit

variable {Ω U I X : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure U} [IsProbabilityMeasure ν]

theorem ae_condCoverGap_le_two_mul {Y : Ω × U → I → ℝ} {b : GoalMean I} {r : Ω → ℝ≥0∞}
    (h : JointBound μ ν Y b r) {φ : (I → ℝ) → ℝ} (hφ : LipschitzTest φ) :
    ∀ᵐ ω ∂μ, condCoverGap μ ν (fun p => φ (Y p)) ω ≤ 2*r ω := by
  obtain ⟨l,u,hl,hu,hh,hw⟩ := h.exists_width hφ
  let T := fun p => ENNReal.ofReal (φ (Y p)+1)
  have h₁ : measurableCover (μ.prod ν) T ≤ᵐ[μ.prod ν] fun p => ENNReal.ofReal (u p+1) :=
    measurableCover_ae_le (hu.add_const 1).ennreal_ofReal (hh.mono fun _ h' =>
      ENNReal.ofReal_le_ofReal (add_le_add_left h'.2 _))
  have h₂ : (fun p => ENNReal.ofReal (l p+1)) ≤ᵐ[μ.prod ν] measurableMinorant (μ.prod ν) T :=
    ae_le_measurableMinorant (hl.add_const 1).ennreal_ofReal (hh.mono fun _ h' =>
      ENNReal.ofReal_le_ofReal (add_le_add_left h'.1 _))
  filter_upwards [hw,Measure.ae_ae_of_ae_prod h₁,Measure.ae_ae_of_ae_prod h₂]
    with ω hω ha hb
  unfold condCoverGap
  rw [tsub_le_iff_right]
  have hm : Measurable fun v => ENNReal.ofReal (u (ω,v)-l (ω,v)) :=
    ((hu.comp measurable_prodMk_left).sub (hl.comp measurable_prodMk_left)).ennreal_ofReal
  refine (lintegral_mono_ae ha).trans (le_trans ?_ (add_le_add hω (lintegral_mono_ae hb)))
  rw [← lintegral_add_left hm]
  exact lintegral_mono fun v => by
    rw [show u (ω,v)+1 = u (ω,v)-l (ω,v)+(l (ω,v)+1) by ring]
    exact ENNReal.ofReal_add_le

variable {α : Measure X} [IsFiniteMeasure α] {D : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure D]

theorem ae_tendsto_condCoverGap_posteriorSpace {x : ∀ n, Ω → Fin n → X}
    {Q : ℕ → Ω → Measure (ProbabilityMeasure X)}
    {f : I → X → ℝ} {b : GoalMean I} (h : IsDirichletProcess α D)
    (hj : JointAS μ α D x Q f b) {φ : (I → ℝ) → ℝ} (hφ : LipschitzTest φ)
    (i : ∀ n : ℕ, Fin (n+1)) (a : ℕ → Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => condCoverGap μ (posteriorSpace D (α.real univ) (n+1))
      (fun z => φ (BridgeLimit.posterior (x (n+1) z.1) (i n) f (Q (n+1) z.1) (a n) z.2)) ω)
        atTop (𝓝 0) := by
  let e := fun k : ℕ => 1/((k:ℝ)+1)
  choose r _ hr hu using fun k => hj (e k) (by unfold e;positivity)
  let W := fun n ω => condCoverGap μ (posteriorSpace D (α.real univ) (n+1))
    (fun z => φ (BridgeLimit.posterior (x (n+1) z.1) (i n) f (Q (n+1) z.1) (a n) z.2)) ω
  have hb : ∀ᵐ ω ∂μ, ∀ k n, W n ω ≤ 2*r k (n+1) ω := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun n => ?_
    have := isProbabilityMeasure_posteriorSpace h (Nat.succ_pos n)
    exact ae_condCoverGap_le_two_mul (hu k _ (i n) (a n)) hφ
  have he : Tendsto (fun k => 2*ENNReal.ofReal (e k)) atTop (𝓝 0) := by
    have h₁ := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [e] using ENNReal.Tendsto.const_mul h₁ (a := 2) (Or.inr ENNReal.ofNat_ne_top)
  filter_upwards [ae_all_iff.mpr hr,hb] with ω hw hω
  refine tendsto_order.2 ⟨fun _ h => (not_lt_of_ge bot_le h).elim,fun t ht => ?_⟩
  obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds ht)).exists
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hw k)] with n hn
  exact lt_of_le_of_lt ((hω k n).trans (mul_le_mul_right hn _)) hk

end NonparametricBayes.OuterTest
