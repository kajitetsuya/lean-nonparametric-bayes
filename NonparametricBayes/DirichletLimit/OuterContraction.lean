/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Donsker.GlivenkoCantelliMeasurable
import EmpiricalProcess.Donsker.GlivenkoCantelliNecessity
import EmpiricalProcess.Statistics.SupportVectorMachineSeries

/-! # Scalar contraction for outer Rademacher expectations
Ray and van der Vaart, EJS 15 (2021), Lemma 2, p. 2232.
Use a lower semicontinuous function of finitely many signed bounds.
The vectors in the supremum need no countability or measurability.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter Real
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace NonparametricBayes.Contraction

variable {n : ℕ}

def score (v : Fin n → ℝ) (e : Fin n → Bool) :=
  ‖(n:ℝ)⁻¹ * ∑ i, boolSign (e i)*v i‖ₑ

def region (v : Fin n → ℝ) := {d : (Fin n → Bool) → ℝ≥0∞ | ∀ e, score v e < d e}

theorem region_open (v : Fin n → ℝ) : IsOpen (region v) := by
  simp only [region,ofPred_forall]
  exact isOpen_iInter_of_finite fun e =>
    isOpen_lt continuous_const (continuous_apply e)

def panel (φ : ℝ → ℝ) (e : Fin n → Bool) (d : (Fin n → Bool) → ℝ≥0∞) :=
  ⨆ v : Fin n → ℝ, (region v).indicator (fun _ => score (φ ∘ v) e) d

theorem panel_measurable (φ : ℝ → ℝ) (e : Fin n → Bool) :
    Measurable (panel φ e) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iSup fun v => (region_open v).lowerSemicontinuous_indicator
    (show 0 ≤ score (φ ∘ v) e from bot_le)

theorem panel_eq (φ : ℝ → ℝ) (e : Fin n → Bool) (d : (Fin n → Bool) → ℝ≥0∞) :
    panel φ e d = ⨆ v : {v : Fin n → ℝ // d ∈ region v}, score (φ ∘ v.val) e := by
  apply le_antisymm
  · refine iSup_le fun v => ?_
    by_cases h : d ∈ region v
    · rw [indicator_of_mem h]
      exact le_iSup (fun w : {w : Fin n → ℝ // d ∈ region w} => score (φ ∘ w.val) e) ⟨v,h⟩
    rw [indicator_of_notMem h]
    exact bot_le
  refine iSup_le fun v => le_iSup_of_le v.val ?_
  rw [indicator_of_mem v.property]

theorem panel_sum_le {φ : ℝ → ℝ} (hφ : ∀ x y, |φ x-φ y| ≤ |x-y|) (hz : φ 0 = 0)
    (d : (Fin n → Bool) → ℝ≥0∞) :
    ∑ e, panel φ e d ≤ 2 * ∑ e, d e := by
  let S := {v : Fin n → ℝ // d ∈ region v}
  have h := SupportVectorMachines.sum_iSup_enorm_contraction_le
    (fun v : S => v.val) (fun _ => φ) (fun _ => hφ) (fun _ => hz)
  have he (f : ℝ → ℝ) : ∑ e, panel f e d =
      ‖(n:ℝ)⁻¹‖ₑ * ∑ e : Fin n → Bool, ⨆ v : S, ‖∑ i, boolSign (e i)*f (v.val i)‖ₑ := by
    rw [Finset.mul_sum]
    simp only [panel_eq,score,Function.comp_apply,eNorm_mul,ENNReal.mul_iSup,S]
  have hd : ∑ e, panel id e d ≤ ∑ e, d e := by
    refine Finset.sum_le_sum fun e _ => ?_
    rw [panel_eq]
    exact iSup_le fun v => (v.property e).le
  refine le_trans ?_ (mul_le_mul_right hd 2)
  rw [he,he,mul_left_comm]
  exact mul_le_mul_right h _

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {F : Set (X → ℝ)}

def liftBound (φ : ℝ → ℝ) (U : (Fin n → X) × (Fin n → Bool) → ℝ≥0∞)
    (p : (Fin n → X) × (Fin n → Bool)) :=
  panel φ p.2 (fun e => U (p.1,e))

theorem liftBound_measurable (φ : ℝ → ℝ) {U : (Fin n → X) × (Fin n → Bool) → ℝ≥0∞}
    (hu : Measurable U) : Measurable (liftBound φ U) := by
  exact measurable_from_prod_countable_left fun e =>
    (panel_measurable φ e).comp (show Measurable (fun x => fun j => U (x,j)) from
      Measurable.of_eval fun j => hu.comp (measurable_id.prodMk measurable_const))

omit [IsProbabilityMeasure P] in
theorem liftBound_mean_le {φ : ℝ → ℝ} (hφ : ∀ x y, |φ x-φ y| ≤ |x-y|) (hz : φ 0 = 0)
    {U : (Fin n → X) × (Fin n → Bool) → ℝ≥0∞} (hu : Measurable U) :
    let μ := (Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)
    (∫⁻ p, liftBound φ U p ∂μ) ≤ 2 * ∫⁻ p, U p ∂μ := by
  dsimp only
  rw [lintegral_prod _ (liftBound_measurable φ hu).aemeasurable,
    lintegral_prod _ hu.aemeasurable, ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [lintegral_rademacherMeasure_eq_sum,lintegral_rademacherMeasure_eq_sum,mul_left_comm]
  exact mul_le_mul_right (panel_sum_le hφ hz (fun e => U (x,e))) _

def image (φ : ℝ → ℝ) (F : Set (X → ℝ)) := (fun f => φ ∘ f) '' F

omit [MeasurableSpace X] in
theorem liftBound_le {φ : ℝ → ℝ}
    {U : (Fin n → X) × (Fin n → Bool) → ℝ≥0∞} (hu : ∀ p, symmetrizedSup F n p ≤ U p)
    {δ : ℝ≥0∞} (hδ : 0 < δ) (p : (Fin n → X) × (Fin n → Bool)) :
    symmetrizedSup (image φ F) n p ≤ liftBound φ (fun z => U z + δ) p := by
  refine iSup₂_le ?_
  rintro _ ⟨f,hf,rfl⟩
  unfold liftBound
  rw [panel_eq]
  have h : (fun e => U (p.1,e)+δ) ∈ region (f ∘ p.1) := by
    intro e
    change score (f ∘ p.1) e < U (p.1,e) + δ
    have he : score (f ∘ p.1) e ≤ U (p.1,e) :=
      le_trans (le_iSup₂_of_le f hf le_rfl) (hu (p.1,e))
    exact lt_of_lt_of_le (ENNReal.lt_add_right (eNorm_ne_top) hδ.ne')
      (add_le_add he le_rfl)
  exact le_iSup_of_le ⟨_,h⟩ le_rfl

theorem outer_contraction {φ : ℝ → ℝ} (hφ : ∀ x y, |φ x-φ y| ≤ |x-y|) (hz : φ 0 = 0)
    (P : Measure X) [IsProbabilityMeasure P] (F : Set (X → ℝ)) (n : ℕ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    let μ := (Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n)
    outerLIntegral μ (symmetrizedSup (image φ F) n) ≤
      2 * (outerLIntegral μ (symmetrizedSup F n)+δ) := by
  intro μ
  let H := measurableCover μ (symmetrizedSup F n)
  have hm : Measurable H := measurable_measurableCover _ _
  have hi : Measurable (fun p => H p + δ) := hm.add measurable_const
  refine (outerLIntegral_le_lintegral (liftBound_measurable φ hi)
    (liftBound_le (le_measurableCover μ _) hδ)).trans ?_
  refine (liftBound_mean_le (P := P) hφ hz hi).trans_eq ?_
  rw [lintegral_add_left hm,lintegral_const,measure_univ,mul_one,
    outerLIntegral_eq_lintegral_measurableCover]


theorem tendsto_outerLIntegral_prod_pi {G : X → ℝ} (hg : Integrable G P)
    (hen : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (hm : ∀ f ∈ F, Measurable f)
    (hc : IsGlivenkoCantelli P F) :
    Tendsto (fun n => outerLIntegral ((Measure.pi fun _ : Fin n => P).prod (rademacherMeasure n))
      (symmetrizedSup F n)) atTop (𝓝 0) := by
  let c := ∫ z, G z ∂P
  have hu : ∀ f ∈ F, |∫ z, f z ∂P| ≤ c := fun f hf =>
    abs_integral_le_integral_abs.trans (integral_mono (hc.1 f hf).abs hg (hen f hf))
  have hmean := (isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi hc.1 hg hen).mp hc
  have hsqrt : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
      (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hlim := (ENNReal.Tendsto.const_mul hmean (Or.inr ENNReal.ofNat_ne_top) (a := 2)).add
    (ENNReal.Tendsto.const_mul hsqrt (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal c))
  simp only [mul_zero,zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => ?_
  have hb : Measurable boolSign := measurable_of_countable _
  let R := fun p : (Fin n → X) × (Fin n → Bool) => ‖(n : ℝ)⁻¹ * ∑ i, boolSign (p.2 i)‖ₑ
  have hr : Measurable R :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hb.comp ((measurable_pi_apply i).comp measurable_snd))).eNorm
  refine (outerLIntegral_mono
    (symmetrizedSup_le_symmetrizedSupCentered_add F (fun f => ∫ y, f y ∂P) hu)).trans ?_
  refine (outerLIntegral_add_le _ _).trans (add_le_add
    (outerLIntegral_symmetrizedSupCentered_le P hm hc.1 n) ?_)
  have hR : Measurable (fun p => ENNReal.ofReal c * R p) := measurable_const.mul hr
  rw [outerLIntegral_of_measurable hR,lintegral_const_mul _ hr]
  apply mul_le_mul_right
  rw [lintegral_prod _ hr.aemeasurable]
  exact (lintegral_mono fun _ => lintegral_enorm_inv_mul_sum_boolSign_le n).trans_eq
    (by rw [lintegral_const,measure_univ,mul_one])

theorem contraction_gc {G : X → ℝ} (hg : Integrable G P)
    (hen : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (hm : ∀ f ∈ F, Measurable f)
    (hc : IsGlivenkoCantelli P F) {φ : ℝ → ℝ} (hφ : ∀ x y, |φ x-φ y| ≤ |x-y|) (hz : φ 0 = 0) :
    IsGlivenkoCantelli P (image φ F) := by
  have hcont : Continuous φ := by
    apply LipschitzWith.continuous (K := 1)
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hφ
  have h₁ : ∀ f ∈ image φ F, Measurable f := by
    rintro _ ⟨f,hf,rfl⟩
    exact hcont.measurable.comp (hm f hf)
  have h₂ : ∀ f ∈ image φ F, ∀ z, |f z| ≤ G z := by
    rintro _ ⟨f,hf,rfl⟩ z
    simpa only [hz,sub_zero,Function.comp_apply] using
      (hφ (f z) 0).trans (by rw [sub_zero];exact hen f hf z)
  have h₃ : ∀ f ∈ image φ F, Integrable f P := fun f hf =>
    hg.mono' (h₁ f hf).aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h₂ f hf z)
  apply (isGlivenkoCantelli_iff_tendsto_outerLIntegral_pi h₃ hg h₂).mpr
  let δ := fun n : ℕ => ENNReal.ofReal (√(n:ℝ))⁻¹
  have he : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,Function.comp_def] using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
      (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hu := ENNReal.Tendsto.const_mul ((tendsto_outerLIntegral_prod_pi hg hen hm hc).add he)
    (Or.inr ENNReal.ofNat_ne_top) (a := 4)
  simp only [zero_add,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (outerLIntegral_empiricalSup_le P h₁ h₃ n).trans ?_
  have hd : 0 < δ n := by unfold δ; positivity
  exact (mul_le_mul_right (outer_contraction hφ hz P F n hd) 2).trans_eq (by
    rw [← mul_assoc];norm_num)

end NonparametricBayes.Contraction
end
