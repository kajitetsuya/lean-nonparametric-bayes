/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FunctionalVariance

/-! # Taking a scalar functional through a centered law
GV (2017), (12.24), pp. 385–386. Separate the series at the center from the error series. Each may converge conditionally.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c t m : ℕ → ℝ} {w : ℕ → ℝ≥0} {a σ : ℝ}

def definedAt (c t : ℕ → ℝ) := sumsTo (fun i => c i*t i) (linearSeries c t)

theorem sumsTo_defined_zero (c : ℕ → ℝ) : sumsTo (fun i => c i*(0:ℝ)) 0 := by
  unfold sumsTo prefixSum
  simp

theorem definedAt_defined_of_summable (h : Summable fun i => c i*t i) : definedAt c t := by
  unfold definedAt linearSeries
  rw [(sumsTo_tsum h).ordered_eq]
  exact sumsTo_tsum h

theorem definedAt_add_and_linearSeries_eq_linearSeries {x : ℕ → ℝ} (ht : definedAt c t)
    (hx : definedAt c x) (σ : ℝ) :
    definedAt c (fun i => t i + σ*x i) ∧
    linearSeries c (fun i => t i + σ*x i) = linearSeries c t + σ*linearSeries c x := by
  have h : sumsTo (fun i => c i*(t i + σ*x i)) (linearSeries c t + σ*linearSeries c x) := by
    rw [show (fun i => c i*(t i + σ*x i)) = fun i => c i*t i + σ*(c i*x i) by
      funext i;ring]
    exact sumsTo.add ht (sumsTo.scale hx σ)
  exact ⟨by unfold definedAt; rw [show linearSeries c _ = _ from h.ordered_eq];exact h,h.ordered_eq⟩

theorem centered_functional {E X : Ω → ℕ → ℝ} (hX : Measurable X)
    (hE : MeasurePreserving E μ (sequenceLaw m w)) (hs : σ ≠ 0)
    (he : ∀ y i, E y i = (X y i-t i)/σ)
    (hc : compatible c w) (ht : definedAt c t) (ha : sumsTo (fun i => c i*m i) a) :
    (∀ᵐ y ∂μ, definedAt c (X y)) ∧
    MeasurePreserving (fun y => (linearSeries c (X y)-linearSeries c t)/σ)
      μ (gaussianReal a (spread c w)) := by
  obtain ⟨hg,hl⟩ := functional_law hc ha
  have hh : ∀ᵐ y ∂μ, definedAt c (X y) ∧
      (linearSeries c (X y)-linearSeries c t)/σ = linearSeries c (E y) := by
    filter_upwards [hE.quasiMeasurePreserving.ae hg] with y hy
    have h := definedAt_add_and_linearSeries_eq_linearSeries ht hy σ
    have h₀ : (fun i => t i + σ*E y i) = X y := by
      funext i
      rw [he,mul_div_cancel₀ _ hs]
      ring
    rw [h₀] at h
    exact ⟨h.1,by rw [h.2,add_sub_cancel_left,mul_div_cancel_left₀ _ hs]⟩
  refine ⟨hh.mono fun _ h => h.1,((measurable_linearSeries c).comp hX |>.sub
    measurable_const).div_const _,?_⟩
  exact (Measure.map_congr (hh.mono fun _ h => h.2)).trans (hl.comp hE).map_eq

theorem ae_sumsTo_drift_and_measurePreserving_bias (hc : compatible c w) (hs : σ ≠ 0) :
    (∀ᵐ t ∂sequenceLaw (fun _ => 0) w,
      sumsTo (fun i => c i*drift (w i) (t i) σ) (bias c w σ t)) ∧
    MeasurePreserving (bias c w σ) (sequenceLaw (fun _ => 0) w)
      (gaussianReal 0 (spread (displacement c w σ) w)) := by
  obtain ⟨ha,hb⟩ := functional_law (displacement_compatible hc hs) (sumsTo_defined_zero _)
  refine ⟨ha.mono fun t ht => ?_,hb⟩
  rw [show (fun i => c i*drift (w i) (t i) σ) = fun i => displacement c w σ i*t i by
    funext i;unfold drift displacement;ring]
  exact ht

end NonparametricBayes.WhiteNoise
