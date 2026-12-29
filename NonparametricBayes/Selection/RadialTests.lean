/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.RadialVariation
public import NonparametricBayes.Testing.IID

/-! # Uniform weighted tests for the radial metric
GV (2017), (8.2), p. 196, and Theorem 10.3, p. 274.
The local testing property holds for all dominated probability
laws, with arbitrary asymmetry, at radius ε/64. The entropy
condition (10.5) instead uses ε/3.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped NNReal ENNReal
namespace NonparametricBayes

variable {X : Type*} [MeasurableSpace X] {μ P Q : Measure X}

theorem mass_signed_le_variation (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Q.real univ-P.real univ ≤ tvDist P Q := by
  have ht := tvDist_triangle (0 : Measure X) P Q
  rw [tvDist_zero_left,tvDist_zero_left] at ht
  linarith

theorem event_signed_le_variation (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {S : Set X} (hs : MeasurableSet S) :
    Q.real S-P.real S ≤ tvDist P Q/2 := by
  have he := mass_signed_le_variation (P.restrict S) (Q.restrict S)
  have hh := mass_signed_le_variation (Q.restrict Sᶜ) (P.restrict Sᶜ)
  rw [measureReal_restrict_apply_univ,measureReal_restrict_apply_univ] at he
  rw [measureReal_restrict_apply_univ,measureReal_restrict_apply_univ,
    measureReal_compl hs,measureReal_compl hs,probReal_univ,probReal_univ,tvDist_comm] at hh
  rw [← tvDist_restrict_add_compl hs]
  linarith

theorem convex_event_laws (μ : Measure X) (S : Set X) (v : ℝ) :
    Convex ℝ≥0 {R : Measure X | (IsProbabilityMeasure R ∧ R ≪ μ) ∧ v < R.real S} := by
  rintro A ⟨⟨hA,hA'⟩,ha⟩ B ⟨⟨hB,hB'⟩,hb⟩ a b _ _ hab
  refine ⟨⟨⟨?_⟩,(hA'.smul_left a).add_left (hB'.smul_left b)⟩,?_⟩
  · simp only [add_apply,smul_apply,measure_univ,ENNReal.smul_def,smul_eq_mul,
      mul_one,← ENNReal.coe_add,hab,ENNReal.coe_one]
  have he : (a:ℝ)+(b:ℝ) = 1 := by exact_mod_cast hab
  change v < (a • A + b • B).real S
  rw [measureReal_def,add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.coe_toReal,← measureReal_def]
  rcases a.coe_nonneg.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_add,show (b:ℝ) = 1 by linarith,one_mul]
    exact hb
  linarith [mul_lt_mul_of_pos_left ha h,mul_le_mul_of_nonneg_left hb.le b.coe_nonneg,
    congrArg (fun r => r*v) he]

theorem testable_radialVariation_test [SigmaFinite μ] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    (B : Measure X) (hp : P ≪ μ) (n : ℕ) {ε c : ℝ} (he : 0 < ε)
    (hc : 0 < c) (hd : ε ≤ radialVariation B P Q) :
    Testable (sampleLaw P n) (fun R => sampleLaw R n)
      {R : Measure X | (IsProbabilityMeasure R ∧ R ≪ μ) ∧ radialVariation B R Q < ε/64}
      (ENNReal.ofReal (c * exp (-(n*ε^2)/8)))
      (ENNReal.ofReal (c⁻¹ * exp (-(n*ε^2)/8))) := by
  obtain ⟨S,hs⟩ := exists_isHahnDecomposition P Q
  have hv := hs.tvDist_eq
  rw [measureReal_compl hs.measurableSet,measureReal_compl hs.measurableSet,
    probReal_univ,probReal_univ] at hv
  let F := {R : Measure X | IsProbabilityMeasure R ∧ R ≪ μ}
  let d := fun A D : Measure X => D.real S - A.real S
  have hu : ε ≤ d P Q := by
    unfold d
    linarith [hd.trans (radialVariation_le B P Q)]
  have hconv : Convex ℝ≥0 {R ∈ F | d R Q < ε/2} := by
    have hset : {R ∈ F | d R Q < ε/2} = {R ∈ F | Q.real S-ε/2 < R.real S} := by
      ext R
      simp only [mem_ofPred_eq,d]
      exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
    rw [hset]
    exact convex_event_laws _ _ _
  have hh := testable_convex_ball_test n hp (F := F) (fun _ h => h.1) (fun _ h => h.2)
    d Q he hc hu (fun R _ => by unfold d; linarith) (fun R h => by
      have := h.1
      have ht := tvDist_le_hellinger P R
      exact (event_signed_le_variation P R hs.measurableSet).trans
        (by linarith [ht.1.trans ht.2])) hconv
  obtain ⟨φ,hm,hb,h₁,h₂⟩ := hh
  refine ⟨φ,hm,hb,h₁,?_⟩
  rintro R ⟨hR,hr⟩
  have := hR.1
  refine h₂ R ⟨hR,?_⟩
  have hv' : tvDist R Q / 64 < ε/64 := lt_of_le_of_lt (le_max_left _ _) hr
  unfold d
  linarith [event_signed_le_variation R Q hs.measurableSet]

end NonparametricBayes
