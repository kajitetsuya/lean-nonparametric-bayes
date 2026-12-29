/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterTail
import NonparametricBayes.SpeciesSampling.ProcessOscillation

/-! # Small oscillation of weighted sums with an integrable envelope
Used for Franssen and van der Vaart (2022), Theorem 1 and Lemmas 10 and 11. A Donsker class with an integrable envelope has small outer mean oscillation for sums with independent weights. The envelope does not have to be square integrable.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Real Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace NonparametricBayes.OuterTest

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {R : Measure ℝ} [IsProbabilityMeasure R] {F : Set (X → ℝ)} {G : X → ℝ}

theorem budget_integrable (hG : Integrable G P) : Integrable (budget P G) P :=
  (hG.abs.const_mul 2).add (integrable_const _)

omit [IsProbabilityMeasure P] in
/-- The bound for centered differences when the envelope is integrable. -/
theorem abs_le_budget {δ : ℝ} (hG : Integrable G P) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z) :
    ∀ h ∈ centeredPairs P F δ, ∀ z, |h z| ≤ budget P G z := by
  have hi : Integrable (fun y => 2*|G y|) P := hG.abs.const_mul _
  have hb : ∀ h ∈ pairDiff F P δ, ∀ z, |h z| ≤ 2*|G z| := by
    rintro _ ⟨f,hf,g,hg',_,rfl⟩ z
    refine (abs_sub (f z) (g z)).trans ?_
    linarith [hg f hf z,hg g hg' z,le_abs_self (G z)]
  rintro _ ⟨h,hh,rfl⟩ z
  exact (abs_sub _ _).trans (add_le_add (hb h hh z) (abs_integral_le_integral_of_envelope hi hb hh))

/-- The outer mean of the weighted sums over a small part of the class, for every number of terms. The envelope only has to be integrable. -/
theorem exists_weighted_tail (hd : IsDonskerL2 P F) (hm : AEMeasurable G P) (hG : Integrable G P)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (hL : lorentzNorm R 2 ≠ ⊤) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ K : ℕ, outerLIntegral ((Measure.pi fun _ : Fin K => P).prod (Measure.pi fun _ : Fin K => R))
      (fun z => ⨆ h ∈ centeredPairs P F δ, ‖∑ i, z.2 i*h (z.1 i)‖ₑ) ≤ B+ENNReal.ofReal √K*ENNReal.ofReal ε := by
  let l := (lorentzNorm R 2).toReal
  have hl : 0 ≤ l := ENNReal.toReal_nonneg
  obtain ⟨δ,hδ,h⟩ := donsker_mean _ hd (show 0 < ε/(4*(l+1)) by positivity)
  obtain ⟨C,hC,hb⟩ :=
      exists_blockMean_le_envelopePrice P (evals (centeredPairs P F δ)) (aemeasurable_budget P hm)
        (budget_integrable hG)
    (fun h => abs_le_budget hG hg h h.2) h
  obtain ⟨B,hB,hB'⟩ :=
      exists_maximum hL
        (show 0 <
          ENNReal.ofReal (ε/2)/(2*(C+1)) from ENNReal.div_pos (by positivity)
            (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hC,by norm_num⟩)))
  refine ⟨δ,hδ,2*C*B,ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC) hB,fun K => ?_⟩
  have h₁ :=
      outerLIntegral_prod_pi_le P (evals (centeredPairs P F δ)) hb (Measure.pi fun _ : Fin K => R)
  simp only [iSup_subtype,evals] at h₁
  refine h₁.trans ?_
  let e := ENNReal.ofReal (ε/2)/(2*(C+1))
  let q := ENNReal.ofReal √(K : ℝ)
  have h₂ : 2*C*e ≤ ENNReal.ofReal (ε/2) := by
    refine (mul_le_mul_left (mul_le_mul_right (le_self_add : C ≤ C+1) 2) e).trans ?_
    exact ENNReal.mul_div_le
  have h₃ : 2*lorentzNorm R 2*ENNReal.ofReal (ε/(4*(l+1))) ≤ ENNReal.ofReal (ε/2) := by
    rw [← ENNReal.ofReal_toReal hL,show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change 2*l*(ε/(4*(l+1))) ≤ ε/2
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc
    2*(C*(∫⁻ w, ⨆ i, ‖w i‖ₑ ∂Measure.pi fun _ : Fin K => R)+(∫⁻ w, layerWeight w ∂Measure.pi fun _ : Fin K => R)*ENNReal.ofReal (ε/(4*(l+1)))) ≤ 2*(C*(B+q*e)+(q*lorentzNorm R 2)*ENNReal.ofReal (ε/(4*(l+1)))) :=
      mul_le_mul_right (add_le_add (mul_le_mul_right (hB' K) _) (mul_le_mul_left (lintegral_layerWeight_le R K) _)) _
    _ = 2*C*B+q*(2*C*e+2*lorentzNorm R 2*ENNReal.ofReal (ε/(4*(l+1)))) := by ring
    _ ≤ 2*C*B+q*(ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2)) := add_le_add le_rfl (mul_le_mul_right (add_le_add h₂ h₃) _)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

/-- For most data sequences, the mean of the weighted sums over a small part of the class is small. -/
theorem exists_eventually_measure_canonLaw_le (hd : IsDonskerL2 P F) (hm : AEMeasurable G P)
    (hG : Integrable G P) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (hL : lorentzNorm R 2 ≠ ⊤) {e κ : ℝ}
      (he : 0 < e) (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, canonLaw P {ω | ENNReal.ofReal √n*ENNReal.ofReal e < ∫⁻ w, ⨆ h ∈ centeredPairs P F δ, ‖∑ i, w i*h (ω i)‖ₑ ∂(Measure.pi fun _ : Fin n => R)} ≤ ENNReal.ofReal κ := by
  obtain ⟨δ,hδ,B,hB,h₁⟩ := exists_weighted_tail hd hm hG hg hL (show 0 < e*κ/2 by positivity)
  refine ⟨δ,hδ,?_⟩
  have h₂ : Tendsto (fun n : ℕ => √(n : ℝ)*(e*κ/2)) atTop atTop := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
  filter_upwards [h₂.eventually_ge_atTop B.toReal,eventually_gt_atTop 0] with n h₃ hn
  have hz : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  let ν := (Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => R)
  let J (z : (Fin n → X) × (Fin n → ℝ)) : ℝ≥0∞ := ⨆ h ∈ centeredPairs P F δ, ‖∑ i, z.2 i*h (z.1 i)‖ₑ
  let M := measurableCover ν J
  have hM : Measurable M := measurable_measurableCover _ _
  let U (x : Fin n → X) : ℝ≥0∞ := ∫⁻ w, M (x,w) ∂(Measure.pi fun _ : Fin n => R)
  have hU : Measurable U := hM.lintegral_prod_right'
  let c := ENNReal.ofReal √(n : ℝ)*ENNReal.ofReal e
  have hc₀ : c ≠ 0 := (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hz).ne' (ENNReal.ofReal_pos.mpr he).ne').ne'
  have hc₁ : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h₄ : ∫⁻ x, U x ∂(Measure.pi fun _ : Fin n => P) ≤ c*ENNReal.ofReal κ := by
    have h₅ : ∫⁻ x, U x ∂(Measure.pi fun _ : Fin n => P) = outerLIntegral ν J := by
      rw [outerLIntegral_eq_lintegral_measurableCover]
      exact (lintegral_prod _ hM.aemeasurable).symm
    rw [h₅]
    refine (h₁ n).trans ?_
    rw [← ENNReal.ofReal_toReal hB,← ENNReal.ofReal_mul hz.le,← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    unfold c
    rw [← ENNReal.ofReal_mul hz.le,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  have h₆ := (mul_meas_ge_le_lintegral hU c).trans h₄
  have h₇ : (Measure.pi fun _ : Fin n => P) {x | c ≤ U x} ≤ ENNReal.ofReal κ := (ENNReal.mul_le_mul_iff_right hc₀ hc₁).mp h₆
  refine le_trans (measure_mono fun ω hω => ?_) (((measurePreserving_canonLaw_init P n).measure_preimage (measurableSet_le measurable_const hU).nullMeasurableSet).trans_le h₇)
  have h₈ : c < ∫⁻ w, J (fun i => ω i,w) ∂(Measure.pi fun _ : Fin n => R) := hω
  exact h₈.le.trans (lintegral_mono fun w => le_measurableCover ν J _)

end NonparametricBayes.OuterTest
end
