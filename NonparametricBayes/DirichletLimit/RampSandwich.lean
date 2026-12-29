/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.TailRamp

/-! # Transfer of scalar tails by test sandwiches
GV (2017), Corollary 12.4, p. 365. Test expectations may require brackets even
when the actual exceedance events are measurable. A measurable
supremum need not be constructed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open SignWalk
open scoped Topology

variable {Ω I T : Type*} [MeasurableSpace Ω] [Nonempty T]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → I → ℝ}
    {c : T → I} {two : Bool} {a d r b : ℝ}

def exceedSet (c : T → I) (two : Bool) (Y : Ω → I → ℝ) (a : ℝ) :=
  {ω | cross c two a (Y ω)}

theorem ramp_sandwich (hd : 0 < d)
    (ha : MeasurableSet (exceedSet c two Y a))
    (hb : MeasurableSet (exceedSet c two Y (a+d)))
    (h : Sandwich P (fun ω => rampTest c two a d (Y ω)) b r) :
    d*P.real (exceedSet c two Y (a+d)) ≤ b+r ∧
      b-r ≤ d*P.real (exceedSet c two Y a) := by
  obtain ⟨l,u,hl,hu,he,hl',hu'⟩ := h
  have upper : (∫ ω, (exceedSet c two Y (a+d)).indicator (fun _ => d) ω ∂P) ≤
      ∫ ω, u ω ∂P := by
    apply integral_mono_ae ((integrable_const _).indicator hb) hu
    filter_upwards [he] with ω hω
    by_cases hx : ω ∈ exceedSet c two Y (a+d)
    · rw [indicator_of_mem hx];exact (le_rampTest hd hx).trans hω.2
    rw [indicator_of_notMem hx];exact (rampTest_mem_Icc_zero c two a hd.le _).1.trans hω.2
  have lower : (∫ ω, l ω ∂P) ≤
      ∫ ω, (exceedSet c two Y a).indicator (fun _ => d) ω ∂P := by
    apply integral_mono_ae hl ((integrable_const _).indicator ha)
    filter_upwards [he] with ω hω
    by_cases hx : ω ∈ exceedSet c two Y a
    · rw [indicator_of_mem hx];exact hω.1.trans (rampTest_mem_Icc_zero c two a hd.le _).2
    rw [indicator_of_notMem hx];exact hω.1.trans (rampTest_nonpos hd hx)
  rw [integral_indicator hb,setIntegral_const,smul_eq_mul,mul_comm] at upper
  rw [integral_indicator ha,setIntegral_const,smul_eq_mul,mul_comm] at lower
  exact ⟨upper.trans hu',hl'.trans lower⟩

/-- The ramp averages of the tail functions `p n` converge to `L`, in the form of eventual upper
and lower bounds. -/
def RampLimits (p : ℕ → ℝ → ℝ) (L : ℝ → ℝ → ℝ) :=
  ∀ a : ℝ, 0 < a → ∀ d ∈ Ioc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    d*p n (a+d) ≤ L a d+ε ∧ L a d-ε ≤ d*p n a

theorem tendsto_common_ramps {p q : ℕ → ℝ → ℝ} {L : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hp : RampLimits p L) (hq : RampLimits q L)
    (ht : ∀ x : ℝ, 0 < x → Tendsto (fun n => q n x) atTop (𝓝 (u x)))
    {x : ℝ} (hx : 0 < x) (hc : ContinuousAt u x) :
    Tendsto (fun n => p n x) atTop (𝓝 (u x)) := by
  have hu : Tendsto (fun d : ℝ => u (x+d)) (𝓝[>] 0) (𝓝 (u x)) := by
    exact hc.tendsto.comp (by simpa using
      (tendsto_const_nhds (x := x)).add (show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
  have hl : Tendsto (fun d : ℝ => u (x-d)) (𝓝[>] 0) (𝓝 (u x)) := by
    exact hc.tendsto.comp (by simpa using
      (tendsto_const_nhds (x := x)).sub (show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
  have hh : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioc (0:ℝ) 1 ∧ d < x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx),
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with d hd ht hs
    exact ⟨⟨hd,hs⟩,ht⟩
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · obtain ⟨d,⟨hd,_⟩,he⟩ := (hh.and (hu.eventually (lt_mem_nhds ha))).exists
    let ε := d*(u (x+d)-a)/4
    have hε : 0 < ε := div_pos (mul_pos hd.1 (sub_pos.mpr he)) (by norm_num)
    have h1 := le_of_tendsto ((ht (x+d) (by linarith [hd.1])).const_mul d)
      ((hq x hx d hd ε hε).mono fun _ h => h.1)
    filter_upwards [hp x hx d hd ε hε] with n hn
    apply lt_of_mul_lt_mul_left _ hd.1.le
    unfold ε at *
    linarith [hn.2]
  obtain ⟨d,⟨hd,hx'⟩,he⟩ := (hh.and (hl.eventually (gt_mem_nhds ha))).exists
  let ε := d*(a-u (x-d))/4
  have hε : 0 < ε := div_pos (mul_pos hd.1 (sub_pos.mpr he)) (by norm_num)
  have h1 := ge_of_tendsto ((ht (x-d) (sub_pos.mpr hx')).const_mul d)
    ((hq (x-d) (sub_pos.mpr hx') d hd ε hε).mono fun _ h => h.2)
  filter_upwards [hp (x-d) (sub_pos.mpr hx') d hd ε hε] with n hn
  rw [sub_add_cancel] at hn
  apply lt_of_mul_lt_mul_left _ hd.1.le
  unfold ε at *
  linarith [hn.1]

end NonparametricBayes.BridgeLimit
