/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.BesovRate

/-! # Homogeneous, intermediate, and sparse rate statements
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 3 and equations (19)–(22), PDF pp. 10–11. The
fine index can be infinite. Finite fine-index sums imply these
single-level hypotheses. The scaling coefficient is explicit.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BesovSeries

open HeavyTailedSeries
open scoped Topology
attribute [local instance] isProbabilityMeasure_scaleLaw isProbabilityMeasure_productPrior
    isMarkovKernel_sample isMarkovKernel_posterior

theorem eta_pos_iff {s p P : ℝ} : 0 < eta s p P ↔ P < (2*s+1)*p := by
  unfold eta;constructor <;> intro h <;> linarith

theorem rate_regular_eq {s p P : ℝ} (h : P < (2*s+1)*p) :
    rate s p P = s/(1+2*s) := by rw [rate,ite_eq_left (eta_pos_iff.mpr h),dense]

theorem rate_sparse_eq {s p P : ℝ} (h : (2*s+1)*p ≤ P) :
    rate s p P = (s-1/p+1/P)/(1+2*(s-1/p)) := by
  rw [rate,ite_eq_right (mt eta_pos_iff.mp (not_lt.mpr h)),sparse,residual]

theorem sparse_eq_dense {s p P : ℝ} (hs : 0 < s) (hp : 1 ≤ p)
    (he : 0 < residual s p P) (h : P = (2*s+1)*p) :
    sparse s p P = dense s := by
  have hl : p ≤ P := by nlinarith
  have hz : eta s p P = 0 := by unfold eta;linarith
  have hd := balanced_dense hs hp hl he hz.ge
  have ht := balanced_sparse hs hp hl he hz.le
  have hi (r a b) (hb : Balanced s p P r a b) : (P-p)/2 = r*P := by
    rcases hb.2.2.2.2.2 with h|h <;> simpa [hz] using h.2
  exact mul_right_cancel₀ (by linarith : P ≠ 0) ((hi _ _ _ ht).symm.trans (hi _ _ _ hd))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Measure ℝ} [IsProbabilityMeasure H] {ψ : Option Wave → E}
    {s p P M C D q A : ℝ} {g : Coeff}

theorem tendsto_all_zones (hs : 0 < s) (hp : 1 ≤ p) (hl : 1 ≤ P)
    (he : 0 < residual s p P) (hg : Envelope s p M g) (hψ : Synthesis ψ P D)
    (hf : IntervalFloor H C q) (hc : 0 ≤ C) (hq : 1 ≤ q) (hh : WeakTail H A) :
    Tendsto (fun n => ∫⁻ y, posterior H n y (lossEvent ψ g (target q (rate s p P) n))
      ∂sample n g) atTop (𝓝 0) := by
  rcases le_total p P with hu|hu
  · exact adaptive_contraction hs hp hu he hg hψ hf hc hq hh (balanced_rate hs hp hu he)
  have he' : 0 < residual s P P := by simpa [residual] using hs
  have ht := adaptive_contraction hs hl le_rfl he' (hg.reduce (by linarith : 0 < P) hu)
    hψ hf hc hq hh (balanced_rate hs hl le_rfl he')
  have h₁ : P < (2*s+1)*p := by nlinarith
  have h₂ : P < (2*s+1)*P := by nlinarith
  rw [rate_regular_eq h₁]
  simpa only [rate_regular_eq h₂] using ht

theorem contraction_homogeneous (hs : 0 < s) (hl : 1 ≤ P)
    (hg : SupEnvelope s M g) (hψ : Synthesis ψ P D)
    (hf : IntervalFloor H C q) (hc : 0 ≤ C) (hq : 1 ≤ q) (hh : WeakTail H A) :
    Tendsto (fun n => ∫⁻ y, posterior H n y (lossEvent ψ g (target q (dense s) n))
      ∂sample n g) atTop (𝓝 0) := by
  have he : 0 < residual s P P := by simpa [residual] using hs
  exact adaptive_contraction hs hl le_rfl he (hg.envelope_reduce (by linarith)) hψ hf hc hq hh
    (balanced_dense hs hl le_rfl he (by unfold eta;nlinarith))

theorem measurableSet_lossEvent [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ψ : Option Wave → E) (g : Coeff) (r : ℝ) : MeasurableSet (lossEvent ψ g r) := by
  have hm : Measurable (synth ψ) := by
    unfold synth
    refine Measurable.add (by fun_prop) ?_
    exact Measurable.tsum fun l => by unfold level block;fun_prop
  exact measurableSet_le measurable_const ((hm.sub measurable_const).norm)

end NonparametricBayes.BesovSeries
