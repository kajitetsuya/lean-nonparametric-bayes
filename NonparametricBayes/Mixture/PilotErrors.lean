/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.SignedSmoother
public import NonparametricBayes.Mixture.MomentEnvelope

/-! # Combining pilot errors on the positive and zero regions
GV (2017), Lemma 9.11, pp. 243–244. Only the positive region
uses a common polynomial expansion. The zero region uses the
error estimates for the individual smoothed pilots.
-/
@[expose] public section
open MeasureTheory Set
namespace NonparametricBayes
variable {I X : Type*} [Fintype I] [MeasurableSpace X]
    {μ : Measure X} {p : X → ℝ} {η δ : ℝ}

def RelativeChange (μ : Measure X) (p q : X → ℝ) (η δ : ℝ) : Prop :=
  ∃ d : X → ℝ, Measurable d ∧ Integrable d μ ∧
    (∀ᵐ x ∂μ, 0 ≤ d x ∧ |q x-p x| ≤ η*p x+d x) ∧ (∫ x, d x ∂μ) ≤ δ

theorem exists_common_change {f : I → X → ℝ} (h : ∀ i, RelativeChange μ p (f i) η δ) :
    ∃ d : X → ℝ, Measurable d ∧ Integrable d μ ∧
      (∀ᵐ x ∂μ, 0 ≤ d x ∧ ∀ i, |f i x-p x| ≤ η*p x+d x) ∧
      (∫ x, d x ∂μ) ≤ Fintype.card I*δ := by
  unfold RelativeChange at h
  choose d hm hi he hb using h
  refine ⟨fun x => ∑ i, d i x,Finset.measurable_sum _ fun i _ => hm i,
    integrable_finsetSum _ fun i _ => hi i,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr he] with x hx
    have hn (i : I) (_ : i ∈ Finset.univ) := (hx i).1
    refine ⟨Finset.sum_nonneg hn,fun i => (hx i).2.trans ?_⟩
    exact add_le_add le_rfl (Finset.single_le_sum hn (Finset.mem_univ i))
  rw [integral_finsetSum _ fun i _ => hi i]
  exact (Finset.sum_le_sum fun i _ => hb i).trans_eq (by simp)

variable {m : ℕ} {v : Fin (m+1) → ℝ} {L : X → ℝ} {s ε : ℝ}

theorem exists_pilot_output_error (hp : IsUnitDensity μ p)
    (hi : Integrable (fun x => (L x/p x)^2) (profileLaw μ p))
    {q : Fin (m+1) → X → ℝ} (hq : ∀ i, RelativeChange μ p (q i) η δ)
    (h : ∀ᵐ x ∂μ, 0 < p x → ∃ a : Fin (m+1) → ℝ, a 0 = p x ∧
      ∀ i, |q i x-∑ j, a j*(s*v i)^j.val| ≤ ε*L x)
    {W : ℝ} (hw : 0 ≤ W) :
    ∃ U e : X → ℝ, Integrable e μ ∧
      (∀ᵐ x ∂μ, ∃ a : Fin (m+1) → ℝ, a 0 = p x ∧
        ∀ i, |q i x-∑ j, a j*(s*v i)^j.val| ≤ U x) ∧
      (∀ᵐ x ∂μ, 0 ≤ e x ∧ (0 < p x → (W*U x)^2 ≤ p x*e x) ∧
        (p x = 0 → W*U x ≤ e x)) ∧
      (∫ x, e x ∂μ) ≤ (W*ε)^2*(∫ x, p x*(L x/p x)^2 ∂μ)+W*((m+1:ℝ)*δ) := by
  obtain ⟨d,_,hd,hd',hcost⟩ := exists_common_change hq
  let U := fun x => if 0 < p x then ε*L x else d x
  let R := fun x => p x*(L x/p x)^2
  have hr : Integrable R μ := hp.relative_integrable hi
  refine ⟨U,fun x => (W*ε)^2*R x+W*d x,(hr.const_mul _).add (hd.const_mul _),?_,?_,?_⟩
  · filter_upwards [h,hd',hp.2.1] with x hx hd₀ hpx
    rcases hpx.eq_or_lt with hh | hh
    · refine ⟨0,by simpa using hh,fun i => ?_⟩
      simpa [U,← hh] using hd₀.2 i
    simpa only [U,ite_eq_left hh] using hx hh
  · filter_upwards [hd',hp.2.1] with x hx hpx
    have hr₀ : 0 ≤ R x := mul_nonneg hpx (sq_nonneg _)
    have h₀ := mul_nonneg hw hx.1
    refine ⟨by positivity,fun hh => ?_,fun hh => ?_⟩
    · unfold U R
      rw [ite_eq_left hh,mul_add]
      refine le_add_of_le_of_nonneg (le_of_eq ?_) (mul_nonneg hpx h₀)
      field_simp
    unfold U
    rw [hh,ite_eq_right (lt_irrefl _)]
    exact le_add_of_nonneg_left (by positivity)
  rw [integral_add (hr.const_mul _) (hd.const_mul _),integral_const_mul,integral_const_mul]
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hcost
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost hw)

end NonparametricBayes
