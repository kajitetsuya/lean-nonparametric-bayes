/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.NormalizedEnergy

/-! # Truncating and repairing an approximate density
GV (2017), Lemma 9.11, pp. 243–244. The positive part is used
for the repair. An additive envelope pays for both sign defects
and any overshoot in the tail.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p t e : X → ℝ} {E : Set X}

def trimProfile (E : Set X) (t : X → ℝ) :=
  E.indicator (fun x => max (t x) 0)

def trimCharge (E : Set X) (p e : X → ℝ) (x : X) :=
  e x+2*Eᶜ.indicator p x

omit [MeasurableSpace X] in
theorem trimProfile_nonneg (E : Set X) (t : X → ℝ) (x : X) : 0 ≤ trimProfile E t x :=
  indicator_nonneg (fun _ _ => le_max_right _ _) _

theorem trimProfile_measurable (hE : MeasurableSet E) (ht : Measurable t) :
    Measurable (trimProfile E t) :=
  (ht.max measurable_const).indicator hE

theorem trimProfile_integrable (hE : MeasurableSet E) (ht : Integrable t μ) :
    Integrable (trimProfile E t) μ :=
  ht.pos_part.indicator hE

omit [MeasurableSpace X] in
theorem trimProfile_bounds (E : Set X) {x : X} (hp : 0 ≤ p x) (he : 0 ≤ e x)
    (h : |t x-p x| ≤ p x/2+e x) :
    |t x-trimProfile E t x| ≤ trimCharge E p e x ∧
    p x ≤ 2*(trimProfile E t x+trimCharge E p e x) ∧
    trimProfile E t x ≤ 2*p x+e x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold trimProfile trimCharge
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx,indicator_of_notMem (notMem_compl_iff.mpr hx)]
    rcases le_total (t x) 0 with ht | ht
    · rw [max_eq_right ht,sub_zero,abs_of_nonpos ht]
      constructor <;> [linarith;constructor <;> linarith]
    rw [max_eq_left ht,sub_self,abs_zero]
    constructor <;> [linarith;constructor <;> linarith]
  rw [indicator_of_notMem hx,indicator_of_mem (mem_compl hx),sub_zero]
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem integrable_trimCharge_and_integral_trimCharge_eq (hE : MeasurableSet E)
    (hp : Integrable p μ) (he : Integrable e μ) :
    Integrable (trimCharge E p e) μ ∧
    (∫ x, trimCharge E p e x ∂μ) = (∫ x, e x ∂μ)+2*∫ x in Eᶜ, p x ∂μ := by
  have hi := (hp.indicator hE.compl).const_mul (2:ℝ)
  refine ⟨he.add hi,?_⟩
  unfold trimCharge
  rw [integral_add he hi,integral_const_mul,integral_indicator hE.compl]

theorem IsUnitDensity.trim_mass_le (hp : IsUnitDensity μ p) (hE : MeasurableSet E)
    (ht : Integrable t μ) (he : Integrable e μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ e x ∧ |t x-p x| ≤ p x/2+e x) :
    1 ≤ 2*((∫ x, trimProfile E t x ∂μ)+(∫ x, e x ∂μ)+2*∫ x in Eᶜ, p x ∂μ) := by
  obtain ⟨hi,hi'⟩ := integrable_trimCharge_and_integral_trimCharge_eq hE hp.2.2.1 he
  have hm := trimProfile_integrable hE ht
  have hl : ∫ x, p x ∂μ ≤ ∫ x, 2*(trimProfile E t x+trimCharge E p e x) ∂μ := by
    apply integral_mono_ae hp.2.2.1 ((hm.add hi).const_mul _)
    filter_upwards [h,hp.2.1] with x hx hx'
    exact (trimProfile_bounds E hx' hx.1 hx.2).2.1
  rwa [hp.2.2.2,integral_const_mul,integral_add hm hi,hi',← add_assoc] at hl

theorem isUnitDensity_integral {u : X → ℝ} (hm : Measurable u) (hn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hi : Integrable u μ) (h : 0 < ∫ x, u x ∂μ) :
    IsUnitDensity μ (fun x => u x/(∫ y, u y ∂μ)) := by
  refine ⟨hm.div_const _,hn.mono fun _ hx => div_nonneg hx h.le,hi.div_const _,?_⟩
  rw [integral_div,div_self h.ne']

end NonparametricBayes
