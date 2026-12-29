/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.SwapCharacterization
public import NonparametricBayes.Posterior.Update

/-! # Fractional powers commute with infinite product updates
Agapiou, Castillo, and Egels, arXiv:2606.20480v2, Equations (1) and (7), PDF pp. 4–5. A product-to-product
Bayes update remains a product after any positive power for which
the new normalizers exist. No infinite likelihood product is formed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.TemperedPosterior

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {w : X → ℝ≥0∞} {v : Y → ℝ≥0∞} {ρ : ℝ}

def valid (P : Measure X) (w : X → ℝ≥0∞) := (∫⁻ x, w x ∂P) ∈ Ioo 0 ∞

def normalize (P : Measure X) (w : X → ℝ≥0∞) := (∫⁻ x, w x ∂P)⁻¹ • w

theorem powered_valid (hr : 0 < ρ) (hu : ρ ≤ 1) (hw : Measurable w) (hz : valid P w) :
    valid P (fun x => w x ^ ρ) := by
  constructor
  · by_contra! h
    have he := (lintegral_eq_zero_iff (hw.pow_const ρ)).mp (nonpos_iff_eq_zero.mp h)
    apply hz.1.ne'
    exact (lintegral_eq_zero_iff hw).mpr (he.mono fun _ hx =>
      (ENNReal.rpow_eq_zero_iff_of_pos hr).mp hx)
  refine lt_of_le_of_lt (lintegral_mono (g := fun x => 1+w x) ?_) ?_
  · intro x
    rcases le_total (w x) 1 with h|h
    · exact (ENNReal.rpow_le_one h hr.le).trans le_self_add
    exact (ENNReal.rpow_le_rpow_of_exponent_le h hu).trans
      ((ENNReal.rpow_one _).le.trans le_add_self)
  rw [lintegral_add_left measurable_const,lintegral_one,measure_univ]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hz.2⟩

omit [IsProbabilityMeasure P] in
theorem weightedUpdate_eq_withDensity_normalize (hw : Measurable w) (hz : valid P w) (F : Measure X)
    :
    weightedUpdate P w F = P.withDensity (normalize P w) := by
  unfold valid at hz
  rw [weightedUpdate,ite_eq_left hz,normalize,withDensity_smul _ hw]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem joint_normalized_eq (_hw : Measurable w) (_hv : Measurable v) (hz : valid P w)
    (ht : valid Q v)
    (z : X × Y) :
    (∫⁻ x, w x ∂P)*((∫⁻ y, v y ∂Q)*(normalize P w z.1*normalize Q v z.2)) = w z.1*v z.2 := by
  simp only [normalize,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm (∫⁻ y, v y ∂Q),← mul_assoc (∫⁻ y, v y ∂Q),ENNReal.mul_inv_cancel ht.1.ne' ht.2.ne,
    one_mul,← mul_assoc,← mul_assoc,ENNReal.mul_inv_cancel hz.1.ne' hz.2.ne,one_mul]

theorem measurePreserving_prod_weightedUpdate {S : X × Y → X × Y} (hs : Function.Involutive S)
    (hp : MeasurePreserving S (P.prod Q) (P.prod Q))
    (hw : Measurable w) (hv : Measurable v) (hz : valid P w) (ht : valid Q v)
    (hr : 0 ≤ ρ) (hz' : valid P (fun x => w x^ρ)) (ht' : valid Q (fun y => v y^ρ))
    (h : MeasurePreserving S ((weightedUpdate P w P).prod (weightedUpdate Q v Q))
      ((weightedUpdate P w P).prod (weightedUpdate Q v Q))) :
    MeasurePreserving S
      ((weightedUpdate P (fun x => w x^ρ) P).prod (weightedUpdate Q (fun y => v y^ρ) Q))
      ((weightedUpdate P (fun x => w x^ρ) P).prod (weightedUpdate Q (fun y => v y^ρ) Q)) := by
  have hm : Measurable (normalize P w) := measurable_const.smul hw
  have hn : Measurable (normalize Q v) := measurable_const.smul hv
  have hm' : Measurable (normalize P (fun x => w x^ρ)) := measurable_const.smul (hw.pow_const ρ)
  have hn' : Measurable (normalize Q (fun y => v y^ρ)) := measurable_const.smul (hv.pow_const ρ)
  rw [weightedUpdate_eq_withDensity_normalize hw hz,weightedUpdate_eq_withDensity_normalize hv ht,
      prod_withDensity hm hn] at h
  rw [weightedUpdate_eq_withDensity_normalize (hw.pow_const ρ) hz',
      weightedUpdate_eq_withDensity_normalize (hv.pow_const ρ) ht',
    prod_withDensity hm' hn']
  have he :=
      (measurePreserving_withDensity_iff_comp_ae_eq hs hp
        (w := fun z : X × Y => normalize P w z.1 * normalize Q v z.2)
    ((hm.comp measurable_fst).mul (hn.comp measurable_snd))).mp h
  apply (measurePreserving_withDensity_iff_comp_ae_eq hs hp (w := fun z : X × Y =>
    normalize P (fun x => w x^ρ) z.1 * normalize Q (fun y => v y^ρ) z.2)
    ((hm'.comp measurable_fst).mul (hn'.comp measurable_snd))).mpr
  filter_upwards [he] with z h
  simp only [Function.comp_apply] at h ⊢
  have hx : w (S z).1*v (S z).2 = w z.1*v z.2 := by
    rw [← joint_normalized_eq hw hv hz ht (S z),← joint_normalized_eq hw hv hz ht z,h]
  simp only [normalize,Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm,mul_mul_mul_comm _ (w z.1^ρ),
    ← ENNReal.mul_rpow_of_nonneg _ _ hr,← ENNReal.mul_rpow_of_nonneg _ _ hr,hx]

end NonparametricBayes.TemperedPosterior
