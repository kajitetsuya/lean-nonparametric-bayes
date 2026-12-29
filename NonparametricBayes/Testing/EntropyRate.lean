/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.RawEntropy

/-! # Comparing whole-sieve entropy assumptions at different radii
GV (2017), (F.1), p. 561. Compare Kaji (2026), Theorem 8, and
the corrected whole-sieve condition in
`NonparametricBayes.Hellinger.MLE.Statements`.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger.MLE
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set (X → ℝ≥0)} {r C s : ℝ}

/-- A deterministic entropy comparison. The factor s represents √n. -/
theorem hBracketingIntegral_le_one (hr : 0 < r) (hs : 0 < s) (hc : 0 ≤ C)
    (h : rawBracketing μ r S ≤ ENNReal.ofReal (C*s*r^2)) :
    hBracketingIntegral μ (max r s⁻¹) S ≤
      ENNReal.ofReal ((1+C)*s*(max r s⁻¹)^2) := by
  let a := max r s⁻¹
  have ha : r ≤ a := le_max_left _ _
  have ha' : s⁻¹ ≤ a := le_max_right _ _
  have hp := hr.trans_le ha
  have he : 1 ≤ s*a := by
    simpa [hs.ne'] using mul_le_mul_of_nonneg_left ha' hs.le
  have ht := hBracketingIntegral_mul_le μ S ((one_le_div hr).mpr ha) r
  rw [div_mul_cancel₀ _ hr.ne'] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_left
    ((padded_le_raw μ r S).trans (add_le_add_right h _)) zero_le).trans ?_)
  rw [← ENNReal.ofReal_add hr.le (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change a/r*(r+C*s*r^2) ≤ (1+C)*s*a^2
  rw [show a/r*(r+C*s*r^2) = a+C*s*a*r by field_simp]
  linarith [mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ C*s*a by positivity)]

/-- If two members are separated at scale r, the rate floor is already
bounded by a fixed multiple of r. -/
theorem raw_rate_floor_le (hr : 0 < r) (hs : 0 < s)
    (h : rawBracketing μ r S ≤ ENNReal.ofReal (C*s*r^2))
    {p q : X → ℝ≥0} (hp : p ∈ S) (hq : q ∈ S) (hc : 0 < C)
    (hd : ENNReal.ofReal r ≤ hdist μ p q) :
    max r s⁻¹ ≤ (1+2*C)*r := by
  have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*s*r^2)).mp
    ((ofReal_two_le_rawBracketing hp hq hd).trans h)
  have h2 : 1 ≤ 2*C*r*s := by
    apply le_of_mul_le_mul_right _ hr
    linarith
  refine max_le (by nlinarith) ?_
  have hh : s⁻¹ ≤ 2*C*r := by
    rw [inv_eq_one_div,div_le_iff₀ hs]
    exact h2
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {δ : ℕ → ℝ}
    {F : ℕ → Set (X → ℝ≥0)} {p : X → ℝ≥0} {f : ℕ → Ω → X → ℝ≥0}

/-- GV (F.1) with the bracketing integral that vanishes at one bracket. -/
def RawSieveCondition (μ : Measure X) (F : ℕ → Set (X → ℝ≥0)) (δ : ℕ → ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < δ n ∧
    rawBracketing μ (δ n) (F n) ≤ ENNReal.ofReal (C*Real.sqrt n*δ n^2)

theorem RawSieveCondition.wholeSieveCondition_padded (h : RawSieveCondition μ F δ) :
    WholeSieveCondition μ F δ := by
  obtain ⟨C,hC,N,hN⟩ := h
  refine ⟨1+C,by positivity,max N 1,?_⟩
  intro n hn
  have hp : 0 < n := (le_max_right _ _).trans hn
  obtain ⟨hr,he⟩ := hN n ((le_max_left _ _).trans hn)
  exact hBracketingIntegral_le_one hr (by positivity) hC.le he

/-- Remove the parametric floor without assuming a lower bound on δ.
The estimator need not be measurable. -/
theorem RawSieveCondition.oPStar_hdist (h : RawSieveCondition μ F δ)
    (hp : ∀ n, p ∈ F n) (hf : ∀ n ω, f n ω ∈ F n)
    (hr : OPStar Pr (fun n ω => hdist μ p (f n ω)) (rate δ)) :
    OPStar Pr (fun n ω => hdist μ p (f n ω)) δ := by
  obtain ⟨C,hC,N,hN⟩ := h
  intro ε hε
  obtain ⟨K,hK,M,hM⟩ := hr ε hε
  refine ⟨max 1 (K*(1+2*C)),by positivity,max (max N M) 1,?_⟩
  intro n hn
  have h1 : 0 < n := by omega
  obtain ⟨hd,he⟩ := hN n (by omega)
  refine le_trans (measure_mono ?_) (hM n (by omega))
  intro ω hw
  have hl := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (K*(1+2*C))) hd.le
  rw [one_mul] at hl
  have hh : ENNReal.ofReal (δ n) ≤ hdist μ p (f n ω) :=
    (ENNReal.ofReal_le_ofReal hl).trans (le_of_lt hw)
  have hb := raw_rate_floor_le hd (by positivity) he (hp n) (hf n ω) hC hh
  have hu : K * rate δ n ≤ max 1 (K*(1+2*C)) * δ n := by
    refine (mul_le_mul_of_nonneg_left hb hK.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hu) hw

end NonparametricBayes
