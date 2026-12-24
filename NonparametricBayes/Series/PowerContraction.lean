/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Rates

/-! # Contraction from a power risk
GV (2017), Definition 8.1 and Example 8.6, pp. 192–195.
A bounded multiple of the rate to any positive integer power
suffices, with varying spaces, distributions, and rates.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem contracts_of_mean_power {I : Type*} {l : Filter I}
    {X Θ : I → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {P : ∀ i, Measure (X i)} {R : ∀ i, Kernel (X i) (Θ i)}
    {d : ∀ i, Θ i → ℝ≥0∞} {r : I → ℝ≥0∞} {k : ℕ} {C : ℝ}
    (hk : 0 < k) (hd : ∀ i, Measurable (d i))
    (hr : ∀ᶠ i in l, r i ∈ Ioo (0:ℝ≥0∞) ∞)
    (h : ∀ᶠ i in l, (∫⁻ x, ∫⁻ θ, d i θ ^ k ∂R i x ∂P i) ≤ ENNReal.ofReal C * r i ^ k) :
    Contracts l P R d r := by
  intro M hm
  let A := fun i => {θ | ENNReal.ofReal (M i) * r i ≤ d i θ}
  have ha (i) : MeasurableSet (A i) := measurableSet_le measurable_const (hd i)
  apply rejects_of_mean ha
  have ht : Tendsto (fun i => ENNReal.ofReal (C/(M i)^k)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := C)).div_atTop ((tendsto_pow_atTop hk.ne').comp hm))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hr,h,hm.eventually (eventually_gt_atTop 0)] with i hi hu hv
  let z := (ENNReal.ofReal (M i) * r i)^k
  have hz : z ≠ 0 := pow_ne_zero k (mul_ne_zero (ENNReal.ofReal_pos.mpr hv).ne' hi.1.ne')
  have hz' : z ≠ ∞ := by
    unfold z
    have := hi.2.ne
    finiteness
  apply (ENNReal.mul_le_mul_iff_right hz hz').mp
  rw [← lintegral_const_mul' _ _ hz']
  refine le_trans (lintegral_mono fun x => ?_) (hu.trans_eq ?_)
  · rw [← setLIntegral_const]
    refine le_trans (setLIntegral_mono' (ha i) (g := fun θ => d i θ ^ k) ?_)
      (setLIntegral_le_lintegral _ _)
    exact fun θ hθ => pow_le_pow_left hθ k
  · unfold z
    rw [mul_pow,mul_right_comm,← ENNReal.ofReal_pow hv.le,← ENNReal.ofReal_mul (by positivity),
      mul_div_cancel₀ C (pow_ne_zero k hv.ne')]

end NonparametricBayes
