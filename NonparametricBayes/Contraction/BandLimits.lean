/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.BandExponent
public import NonparametricBayes.Contraction.BandContraction

/-! # Exponential and almost sure limits inside a sieve
GV (2017), Theorem 8.19(a)–(b), p. 207. Both conclusions use a
fixed sufficiently large multiplier. Only the miss term is charged
against the prior. The evidence witness is separate from the sieve.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {I : Type*} {L : Filter I} {Θ X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]

theorem eventually_band_le (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (d : ∀ i, Θ i → ℝ) (hd : ∀ i, Measurable (d i))
    (S : ∀ i, Set (Θ i)) (hs : ∀ i, MeasurableSet (S i))
    {r v : I → ℝ} {c k : ℝ} (hc : 0 < c) (hk : 1 ≤ k)
    (hr : ∀ᶠ i in L, 0 < r i) (hv : ∀ᶠ i in L, 1 ≤ v i)
    (J : ℕ)
    (h : ∀ᶠ i in L, ∃ W : Set (Θ i), MeasurableSet W ∧ 0 < π i W ∧
      (∀ θ ∈ W, ∃ hf : FiniteKL (P i) (K i θ), (kl (P i) (K i θ)).toReal ≤ v i ∧
        centeredLogMoment (P i) (K i θ) k hf ≤ ENNReal.ofReal ((Real.sqrt (v i))^k)) ∧
      BandCosts (P i) (K i) (π i) W (S i) (d i) (r i) (v i) c J) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ i in L,
      P i {x | layerDecay (v i) ≤ R i x {θ | θ ∈ S i ∧ (m:ℝ)*r i < d i θ}} ≤
        ENNReal.ofReal ((Real.sqrt (v i))^(-k)) + ENNReal.ofReal (4 * Real.exp (-v i)) := by
  have ht : Tendsto (fun m : ℕ => c*(m:ℝ)^2) atTop atTop := by
    have hh : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [sq] using (hh.atTop_mul_atTop₀ hh).const_mul_atTop hc
  filter_upwards [eventually_ge_atTop J,eventually_gt_atTop 0,ht.eventually
    (eventually_ge_atTop 2)] with m hm hp hm'
  filter_upwards [hr,hv,h] with i hi he hu
  obtain ⟨W,hW,hw,hk',hc'⟩ := hu
  have h1 : 2*v i ≤ layerScale c (v i) m :=
    mul_le_mul_of_nonneg_right hm' (zero_le_one.trans he)
  exact (hR i).band_exponential_le (hs i) (hd i) hW hw.ne' hc' hi hm hp he h1 hk hk'

omit [∀ i, IsProbabilityMeasure (P i)] in
/-- Fixed-band exponential error tends to zero when the information diverges. -/
theorem tendsto_band_exponential {v : I → ℝ} {k : ℝ} (hv : Tendsto v L atTop)
    (hk : 1 ≤ k) {E : ∀ i, Set (X i)}
    (h : ∀ᶠ i in L, P i (E i) ≤ ENNReal.ofReal ((Real.sqrt (v i))^(-k)) +
      ENNReal.ofReal (4 * Real.exp (-v i))) :
    Tendsto (fun i => P i (E i)) L (𝓝 0) := by
  have hu := ENNReal.tendsto_ofReal ((tendsto_rpow_neg_atTop (by linarith : 0 < k)).comp
    (Real.tendsto_sqrt_atTop.comp hv))
  have he := ENNReal.tendsto_ofReal
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hv).const_mul 4)
  have hl := hu.add he
  simp only [mul_zero,ENNReal.ofReal_zero,zero_add] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => bot_le) h

theorem ae_eventually_notMem_of_band_exponential {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    {Q : ∀ n, Measure (Y n)} [∀ n, IsProbabilityMeasure (Q n)] {Z : ∀ n, Ω → Y n}
    (hz : ∀ n, MeasurePreserving (Z n) μ (Q n))
    {v : ℕ → ℝ} {k : ℝ} (hv : ∀ᶠ n in atTop, 0 < v n) (hk : 1 ≤ k)
    (hs : Summable (fun n => (Real.sqrt (v n))^(-k)))
    {E : ∀ n, Set (Y n)}
    (h : ∀ᶠ n in atTop, Q n (E n) ≤ ENNReal.ofReal ((Real.sqrt (v n))^(-k)) +
      ENNReal.ofReal (4 * Real.exp (-v n))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Z n ω ∉ E n := by
  have he := scaled_exp_summable zero_lt_one (by linarith : 0 ≤ k) hv hs
  simp only [one_mul] at he
  refine ae_eventually_notMem_of_measurePreserving hz E (hs.add (he.mul_left 4)) ?_
  filter_upwards [h,hv] with n hn hn'
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hn

end NonparametricBayes
