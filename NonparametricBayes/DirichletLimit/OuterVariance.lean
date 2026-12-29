/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.ClippedMean
import EmpiricalProcess.Donsker.GlivenkoCantelliEnvelope
import EmpiricalProcess.Bootstrap.RademacherLimsup

/-! # Outer means from local tail probabilities
GV (2017), Theorem 12.2, pp. 364–365. A measurable cover of a
delete-one statistic can be chosen independently of the deleted coordinate.
This permits a variance estimate without countable witnesses.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Real Set Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace NonparametricBayes.OuterTest

variable {X T : Type*} [MeasurableSpace X] {n : ℕ}

def rowNorm (H : T → X → ℝ) (n : ℕ) (z : Fin n → X) :=
  ⨆ t, ‖(√(n:ℝ))⁻¹ * ∑ i, H t (z i)‖ₑ

def partialNorm (H : T → X → ℝ) (S : Finset (Fin n)) (z : ℕ → X) :=
  ⨆ t, ‖(√(n:ℝ))⁻¹ * ∑ i ∈ S, H t (z i)‖ₑ

def piece (H : T → X → ℝ) (S : Finset (Fin n)) (z : S → X) :=
  ⨆ t, ‖(√(n:ℝ))⁻¹ * ∑ i, H t (z i)‖ₑ

def proxy (P : Measure X) (H : T → X → ℝ) (S : Finset (Fin n)) (z : ℕ → X) :=
  measurableCover (Measure.pi fun _ : {i : Fin n // i ∈ S} => P) (piece H S) (fun i => z i.val)

variable (P : Measure X) [IsProbabilityMeasure P] (H : T → X → ℝ)

omit [IsProbabilityMeasure P] in
theorem proxy_measurable (S : Finset (Fin n)) : Measurable (proxy P H S) :=
  (measurable_measurableCover _ _).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

omit [IsProbabilityMeasure P] in
theorem dependsOn_proxy (S : Finset (Fin n)) :
    DependsOn (proxy P H S) ((fun i : Fin n => i.val) '' (S : Set (Fin n))) := by
  intro x y h
  have he : (fun i : S => x i.val) = fun i : S => y i.val :=
    funext fun i => h _ ⟨i.val,i.property,rfl⟩
  unfold proxy
  rw [he]

theorem proxy_eq (S : Finset (Fin n)) :
    proxy P H S =ᵐ[canonLaw P] measurableCover (canonLaw P) (partialNorm H S) := by
  let f := fun x : Fin n → X => piece H S (fun i => x i.val)
  have he : partialNorm H S = fun ω : ℕ → X => f (fun i => ω i) := by
    funext ω
    unfold f partialNorm piece
    exact iSup_congr fun t => by rw [← S.sum_attach (fun i => H t (ω i))];rfl
  rw [he]
  have heq : measurableCover (Measure.pi fun _ : Fin n => P) f =ᵐ[Measure.pi fun _ : Fin n => P]
      fun x => measurableCover (Measure.pi fun _ : {i : Fin n // i ∈ S} => P) (piece H S) (fun i => x i.val) := by
    have k := measurableCover_comp_fst_comp_ae_eq
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => X) (fun i => i ∈ S))
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => P) (fun i => i ∈ S))
      (piece H S)
    have hi : (Subtype.fintype fun i : Fin n => i ∈ S) = FinsetCoe.fintype S := Subsingleton.elim _ _
    rw [hi] at k
    exact k
  exact ((measurableCover_canonLaw_comp_init_ae_eq P n f).trans
    ((measurePreserving_canonLaw_init P n).quasiMeasurePreserving.ae_eq_comp heq)).symm

theorem proxy_ae_eq_measurableCover_pi (n : ℕ) :
    proxy P H (Finset.univ : Finset (Fin n)) =ᵐ[canonLaw P]
      fun z => measurableCover (Measure.pi fun _ : Fin n => P) (rowNorm H n) (fun i => z i) :=
  (proxy_eq P H _).trans (measurableCover_canonLaw_comp_init_ae_eq P n (rowNorm H n))

variable {G : X → ℝ}

omit [IsProbabilityMeasure P] [MeasurableSpace X] in
theorem drop_bounds (hg : ∀ t x, |H t x| ≤ G x) (i : Fin n) (ω : ℕ → X) :
    let c := ENNReal.ofReal ((√(n:ℝ))⁻¹*G (ω i))
    let U := (Finset.univ : Finset (Fin n))
    partialNorm H U ω ≤ partialNorm H (U.erase i) ω + c ∧
    partialNorm H (U.erase i) ω ≤ partialNorm H U ω + c := by
  intro c U
  have h (t : T) :
      let a := (√(n:ℝ))⁻¹*∑ j ∈ U, H t (ω j)
      let b := (√(n:ℝ))⁻¹*∑ j ∈ U.erase i, H t (ω j)
      ‖a-b‖ₑ ≤ c := by
    dsimp only
    rw [← mul_sub,Finset.sum_erase_eq_sub (Finset.mem_univ i),sub_sub_cancel,
      Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (√(n:ℝ))⁻¹)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hg t _) (by positivity))
  constructor
  · refine iSup_le fun t => ?_
    let a := (√(n:ℝ))⁻¹*∑ j ∈ U, H t (ω j)
    let b := (√(n:ℝ))⁻¹*∑ j ∈ U.erase i, H t (ω j)
    calc
      ‖a‖ₑ = ‖b+(a-b)‖ₑ := by rw [add_comm,sub_add_cancel]
      _ ≤ _ := (eNorm_add_le _ _).trans (add_le_add (le_iSup_of_le t le_rfl) (h t))
  refine iSup_le fun t => ?_
  let a := (√(n:ℝ))⁻¹*∑ j ∈ U, H t (ω j)
  let b := (√(n:ℝ))⁻¹*∑ j ∈ U.erase i, H t (ω j)
  calc
    ‖b‖ₑ = ‖a-(a-b)‖ₑ := by rw [sub_sub_cancel]
    _ ≤ _ := eNorm_sub_le.trans (add_le_add (le_iSup_of_le t le_rfl) (h t))

theorem aeProxy {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {Z : Y → ℝ≥0∞} (hz : AEMeasurable Z μ) :
    measurableCover μ Z =ᵐ[μ] Z :=
  ((measurableCover_ae_le hz.measurable_mk hz.ae_eq_mk.le).trans hz.ae_eq_mk.symm.le).antisymm
    (.of_forall (le_measurableCover μ Z))

theorem outer_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {Z W : Y → ℝ≥0∞} (hw : AEMeasurable W μ) (h : ∀ y, Z y ≤ W y) :
    outerLIntegral μ Z ≤ ∫⁻ y, W y ∂μ := by
  rw [outerLIntegral_eq_lintegral_measurableCover]
  exact lintegral_mono_ae ((measurableCover_mono_ae (Eventually.of_forall h)).trans
    (aeProxy hw).le)

theorem ae_abs_clipped_le (hm : AEMeasurable G P) (hn : ∀ x, 0 ≤ G x)
    (hg : ∀ t x, |H t x| ≤ G x) (i : Fin n) (M : ℕ) :
    ∀ᵐ ω ∂canonLaw P, |clipped M (proxy P H (Finset.univ : Finset (Fin n)) ω) -
      clipped M (proxy P H (Finset.univ.erase i) ω)| ≤ (√(n:ℝ))⁻¹*G (ω i) := by
  let U := (Finset.univ : Finset (Fin n))
  let V := U.erase i
  let c := fun ω : ℕ → X => ENNReal.ofReal ((√(n:ℝ))⁻¹*G (ω i))
  have hmp : MeasurePreserving (fun ω : ℕ → X => ω i) (canonLaw P) P :=
    ⟨measurable_pi_apply _,map_canonSample P i⟩
  have hc : AEMeasurable c (canonLaw P) :=
    (aemeasurable_const.mul (hm.aestronglyMeasurable.comp_measurePreserving hmp).aemeasurable).ennreal_ofReal
  have h (A B : Finset (Fin n)) (h' : ∀ ω, partialNorm H A ω ≤ partialNorm H B ω + c ω) :
      ∀ᵐ ω ∂canonLaw P, proxy P H A ω ≤ proxy P H B ω + c ω := by
    have hu := (measurableCover_mono_ae (μ := canonLaw P)
      (show partialNorm H A ≤ᵐ[canonLaw P] partialNorm H B + c from .of_forall h')).trans
      (measurableCover_add_ae_le (μ := canonLaw P) (S := partialNorm H B) (T := c))
    filter_upwards [hu,proxy_eq P H A,proxy_eq P H B,
      aeProxy hc] with ω hω ha hb he
    rw [ha,hb,← he]
    exact hω
  filter_upwards [h U V (fun ω => (drop_bounds H hg i ω).1),
    h V U (fun ω => (drop_bounds H hg i ω).2)] with ω h₁ h₂
  have h₀ := mul_nonneg (by positivity : 0 ≤ (√(n:ℝ))⁻¹) (hn (ω i))
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (clipped_add_le h₀ h₁ M),
    sub_le_iff_le_add'.mpr (clipped_add_le h₀ h₂ M)⟩


theorem variance_clipped_le_integral_sq (hm : AEMeasurable G P) (hn : ∀ x, 0 ≤ G x)
    (hi : Integrable (fun x => G x^2) P) (hg : ∀ t x, |H t x| ≤ G x)
    (hN : 0 < n) (M : ℕ) :
    variance (fun ω => clipped M (proxy P H (Finset.univ : Finset (Fin n)) ω)) (canonLaw P) ≤
      ∫ x, G x^2 ∂P := by
  let U := (Finset.univ : Finset (Fin n))
  let f := fun x => clipped M (proxy P H U x)
  let g := fun (i : ℕ) (x : ℕ → X) =>
    if h : i < n then clipped M (proxy P H (U.erase ⟨i,h⟩) x) else 0
  have hfm : Measurable f := (clipped_measurable M).comp (proxy_measurable _ _ _)
  have hfd : DependsOn f (Finset.range n : Set ℕ) := by
    intro x y he
    have h := dependsOn_image_val (dependsOn_proxy P H U) (S := Finset.range n)
      (fun i _ => Finset.mem_range.mpr i.isLt)
    exact congrArg (clipped M) (h he)
  have hgm (i) : Measurable (g i) := by
    unfold g
    split_ifs
    · exact (clipped_measurable M).comp (proxy_measurable _ _ _)
    exact measurable_const
  have hgd (i) (hi : i ∈ Finset.range n) :
      DependsOn (g i) ((Finset.range n).erase i : Set ℕ) := by
    have h : i < n := Finset.mem_range.mp hi
    have he := dependsOn_image_val (dependsOn_proxy P H (U.erase ⟨i,h⟩))
      (S := (Finset.range n).erase i) (fun j hj => Finset.mem_erase.mpr
        ⟨fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he),Finset.mem_range.mpr j.isLt⟩)
    intro x y hxy
    simp only [g,dite_eq_left h]
    exact congrArg (clipped M) (he hxy)
  have hb (x : ℝ≥0∞) : |clipped M x| ≤ M := by
    rw [abs_of_nonneg (clipped_nonneg _ _)]
    exact clipped_le _ _
  have hg' (i x) : |g i x| ≤ M := by
    unfold g
    split_ifs
    · exact hb _
    simp
  have he := efronStein measurable_canonSample (iIndepFun_canonSample P) n f g M
    hfm (fun _ => hb _) hfd hgm hg' hgd
  have hv (i : ℕ) (hi' : i ∈ Finset.range n) :
      (∫ ω, (f ω - g i ω)^2 ∂canonLaw P) ≤ (n:ℝ)⁻¹*(∫ z, G z^2 ∂P) := by
    have hj : i < n := Finset.mem_range.mp hi'
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
    rw [show (∫ z, G z^2 ∂P) = (∫ ω, G (ω i)^2 ∂canonLaw P) by
      have hgi : AEStronglyMeasurable (fun x => G x ^ 2)
          ((canonLaw P).map (canonSample i)) := by rw [map_canonSample];exact hi.aestronglyMeasurable
      have heq := integral_map (measurable_canonSample i).aemeasurable hgi
      rw [map_canonSample] at heq
      exact heq,← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((hmp.integrable_comp_of_integrable hi).const_mul _) ?_
    filter_upwards [ae_abs_clipped_le P H hm hn hg ⟨i,hj⟩ M] with ω hω
    simp only [g,dite_eq_left hj,f]
    have h' := pow_le_pow_left₀ (abs_nonneg _) hω 2
    rw [sq_abs,mul_pow,inv_pow,sq_sqrt (by positivity)] at h'
    exact h'
  change variance f (canonLaw P) ≤ _
  rw [variance_eq_integral hfm.aemeasurable]
  refine he.trans ((Finset.sum_le_sum hv).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul]


def smallChance (v ε : ℝ) := ENNReal.ofReal (min (1/2) (ε*(ε/(8*(v+1)))/8))

theorem smallChance_pos {v ε : ℝ} (hv : 0 ≤ v) (he : 0 < ε) : 0 < smallChance v ε := by
  unfold smallChance
  positivity

theorem outerLIntegral_pi_le (hm : AEMeasurable G P) (hn : ∀ x, 0 ≤ G x)
    (hi : Integrable (fun x => G x^2) P) (hg : ∀ t x, |H t x| ≤ G x)
    (hN : 0 < n) {ε : ℝ} (he : 0 < ε)
    (hp : canonLaw P {ω | ENNReal.ofReal (ε/8) < rowNorm H n (fun i => ω i)} ≤
      smallChance (∫ z, G z^2 ∂P) ε) :
    outerLIntegral (Measure.pi fun _ : Fin n => P) (rowNorm H n) ≤ ENNReal.ofReal ε := by
  let Y := fun ω : ℕ → X => rowNorm H n (fun i => ω i)
  let W := measurableCover (canonLaw P) Y
  have hw : Measurable W := measurable_measurableCover _ _
  have hw' : proxy P H (Finset.univ : Finset (Fin n)) =ᵐ[canonLaw P] W :=
    proxy_eq P H _
  have hu : ∀ M : ℕ, variance (fun ω => clipped M (W ω)) (canonLaw P) ≤ ∫ z, G z^2 ∂P := by
    intro M
    refine le_trans (le_of_eq (variance_congr ?_))
        (variance_clipped_le_integral_sq P H hm hn hi hg hN M)
    exact hw'.symm.mono fun _ h => congrArg (clipped M) h
  have hl : canonLaw P {ω | ENNReal.ofReal (ε/8) < W ω} ≤
      smallChance (∫ z, G z^2 ∂P) ε :=
    (measure_lt_eq_measure_lt_measurableCover (μ := canonLaw P) (T := Y) _).symm.trans_le hp
  have hv : 0 ≤ (∫ z, G z^2 ∂P) := integral_nonneg fun _ => sq_nonneg _
  have ht := clipped_control_le hw hv he hu hl
  rw [outerLIntegral_eq_lintegral_measurableCover,
    ← (measurePreserving_canonLaw_init P n).lintegral_comp (measurable_measurableCover _ _)]
  exact (lintegral_congr_ae ((proxy_ae_eq_measurableCover_pi P H n).symm.trans hw')).trans_le ht

end NonparametricBayes.OuterTest
end
