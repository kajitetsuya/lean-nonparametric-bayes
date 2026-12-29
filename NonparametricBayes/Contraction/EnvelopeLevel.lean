/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ExponentialEvidence
public import NonparametricBayes.Divergence.Separation

/-! # Inverse tail levels for likelihood envelopes
GV (2017), Problem 8.8, p. 230. The definition uses multiplication
by the threshold instead of division. Extended values avoid an
integrability convention for the inverse at zero distance.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- Supremum of the positive levels u where the envelope tail mean
is at least u times r. The supremum of an empty family is zero. -/
def envelopeLevel (P : Measure X) (m : X → ℝ≥0∞) (r : ℝ≥0∞) :=
  ⨆ u : ℝ, ⨆ (_ : 0 < u), ⨆ (_ : ENNReal.ofReal u * r ≤
    ∫⁻ x in {y | ENNReal.ofReal u ≤ m y}, m x ∂P), ENNReal.ofReal u

theorem above_envelope_level_lt {m : X → ℝ≥0∞} {r : ℝ≥0∞} {u : ℝ}
    (hu : 0 < u) (h : envelopeLevel P m r < ENNReal.ofReal u) :
    (∫⁻ x in {y | ENNReal.ofReal u ≤ m y}, m x ∂P) < ENNReal.ofReal u * r := by
  by_contra! he
  exact h.not_ge (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le he le_rfl)))

theorem envelope_level_le_mean {m : X → ℝ≥0∞} {r : ℝ≥0∞} (hr : r ≠ 0) (hrt : r ≠ ∞) :
    envelopeLevel P m r ≤ (∫⁻ x, m x ∂P) / r := by
  refine iSup_le fun u => iSup_le fun _ => iSup_le fun h =>
    (ENNReal.le_div_iff_mul_le (.inl hr) (.inl hrt)).mpr ?_
  exact h.trans (setLIntegral_le_lintegral _ _)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Domination is required only almost everywhere under the truth. -/
theorem tailPower_le_ofReal_mul_of_envelope (ha : P ≪ Q) {m : X → ℝ≥0∞}
    (hm : ∀ᵐ x ∂P, P.rnDeriv Q x ≤ m x)
    {r : ℝ≥0∞} {u : ℝ} (hu : 0 < u) (h : envelopeLevel P m r < ENNReal.ofReal u) :
    tailPower P Q (4+u) 1 ≤ ENNReal.ofReal u * r := by
  let A := {y | ENNReal.ofReal u ≤ m y}
  have he : ∀ᵐ x ∂P, ENNReal.ofReal (exp (llr P Q x)) ≤ m x := by
    filter_upwards [hm,exp_llr_of_ac P Q ha] with x hx he
    rw [he]
    exact ENNReal.ofReal_toReal_le.trans hx
  have hs : tailEvent P Q (4+u) ≤ᵐ[P] A := by
    filter_upwards [he] with x hx
    intro htail
    change log (4+u) < llr P Q x at htail
    have h1 := (Real.log_lt_iff_lt_exp (by positivity : 0 < 4+u)).mp htail
    exact (ENNReal.ofReal_le_ofReal (by linarith : u ≤ exp (llr P Q x))).trans hx
  rw [tailPower_of_ac ha]
  simp only [one_mul]
  exact (lintegral_mono_ae (ae_restrict_of_ae he)).trans
    ((lintegral_mono' (Measure.restrict_mono_ae hs) le_rfl).trans
      (above_envelope_level_lt hu h).le)

theorem klUpperCoeff_add_two_le_add {u : ℝ} (hu : 0 ≤ u) :
    klUpperCoeff (4+u) + 2*u + bernsteinUpperCoeff (4+u) 1 / 2 ≤ 12 + 4*u := by
  have hs := Real.sq_sqrt (show 0 ≤ 4+u by positivity)
  have h : √(4+u) ≤ 2 + u/4 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg u]⟩
  unfold klUpperCoeff bernsteinUpperCoeff
  nlinarith

end NonparametricBayes
