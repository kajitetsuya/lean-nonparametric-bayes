/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.PilotErrors

/-! # Finite-sample smoothing approximation with zeros allowed
GV (2017), Lemmas 9.10–9.11, pp. 242–244. A common polynomial
bound on the positive region suffices. No relative moment
condition on the zero set is assumed.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {m : ℕ} {v w : Fin (m+1) → ℝ}

theorem Extrapolates.exists_approximate {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {k : X → X → ℝ} {p L : X → ℝ} {E : Set X}
    {f : Fin (m+1) → X → ℝ} {W ε s η δ τ : ℝ}
    (hw : Extrapolates m v w) (hW : W = ∑ i, |w i|)
    (h : SmoothingDensity μ k) (hp : IsUnitDensity μ p)
    (hi : Integrable (fun x => (L x/p x)^2) (profileLaw μ p))
    (hf : ∀ i, IsUnitDensity μ (f i))
    (hin : ∀ i, RelativeChange μ p (f i) (1/(2*(1+W))) δ)
    (hout : ∀ i, RelativeChange μ p (smoothProfile μ k (f i)) η δ)
    (hpoly : ∀ᵐ y ∂μ, 0 < p y → ∃ a : Fin (m+1) → ℝ, a 0 = p y ∧
      ∀ i, |smoothProfile μ k (f i) y-∑ j, a j*(s*v i)^j.val| ≤ ε*L y)
    (hE : MeasurableSet E) (ht : (∫ x in Eᶜ, p x ∂μ) ≤ τ)
    (hm : (1+W)*((m+1:ℝ)*δ)+2*τ < 1/2) :
    ∃ q : X → ℝ, IsUnitDensity μ q ∧ (∀ x ∉ E, q x = 0) ∧
      hellingerSq (profileLaw μ p) (profileLaw μ (smoothProfile μ k q)) ≤
        ENNReal.ofReal (4*((W*ε)^2*(∫ x, p x*(L x/p x)^2 ∂μ)+(1+2*W)*((m+1:ℝ)*δ)+2*τ)) := by
  subst W
  have h₀ : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨d,hd,hj,hb,hc⟩ := exists_common_change hin
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hc
  have hb' : ∀ᵐ x ∂μ, 0 ≤ d x ∧ ∀ i, |f i x-p x| ≤ p x/(2*(1+∑ j, |w j|))+d x := by
    simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hb
  obtain ⟨U,e,he,hu,ha,he'⟩ := exists_pilot_output_error hp hi hout hpoly h₀
  have hc' := mul_le_mul_of_nonneg_left hc (add_nonneg zero_le_one h₀)
  obtain ⟨q,hq,hq',hq''⟩ := hw.exists_trim h hf hp hp hE hd hj s hb' (by linarith) hu he ha
  exact ⟨q,hq,hq',hq''.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

end NonparametricBayes
