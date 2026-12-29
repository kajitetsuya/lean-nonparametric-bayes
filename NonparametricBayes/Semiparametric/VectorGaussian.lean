/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.GaussianDensity
public import NonparametricBayes.Semiparametric.LocalChart

/-! # The normal limit for a vector parameter
The setting of GV (2017), Theorems 12.8–9, pp. 371–376, for a parameter in a finite-dimensional inner product space. The information is a symmetric positive definite operator. The limit law for the parameter, with localization scale `s`, has the density proportional to the exponential of the quadratic expansion. A moment bound depends on the score and on a lower bound on the information only.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality.Vector

open GaussianDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- A symmetric positive definite operator. -/
structure Information where
  /-- The operator. -/
  map : E →L[ℝ] E
  symmetric : (map : E →ₗ[ℝ] E).IsSymmetric
  positive : ∀ v, v ≠ 0 → 0 < inner ℝ v (map v)

/-- A linear isomorphism that transforms the quadratic form into the squared norm. -/
def Information.root (I : Information E) : E ≃L[ℝ] E := (exists_root I.symmetric I.positive).choose

theorem Information.root_spec (I : Information E) : Root I.map I.root := (exists_root I.symmetric I.positive).choose_spec

/-- The adjoint of the root, applied to the score. -/
def Information.dual (I : Information E) (G : E) : E := ContinuousLinearMap.adjoint (I.root : E →L[ℝ] E) G

/-- A lower bound on the information. -/
def Information.Floor (I : Information E) (c : ℝ) : Prop := ∀ v, c*‖v‖^2 ≤ inner ℝ v (I.map v)

/-- The weight `1 + ‖s • (t - θ)‖ ^ 2` on the local errors. -/
def weight (θ : E) (s : ℝ) (t : E) : ℝ := 1+‖s • (t-θ)‖^2
/-- The local quadratic log-likelihood with score `G` and information operator `I`. -/
def quadratic (θ : E) (s : ℝ) (I : Information E) (G t : E) : ℝ :=
  inner ℝ (s • (t-θ)) G-inner ℝ (s • (t-θ)) (I.map (s • (t-θ)))/2

/-- The coordinates in which the limit law is standard normal. -/
def chart (θ : E) (s : ℝ) (I : Information E) (G z : E) : E := θ+s⁻¹ • I.root (I.dual G+z)

theorem root_square_eq (I : Information E) (z : E) : inner ℝ (I.root z) (I.map (I.root z)) =
    ‖z‖^2 := by
  rw [I.root_spec,real_inner_self_eq_norm_sq]

theorem root_score_eq (I : Information E) (G z : E) : inner ℝ (I.root z) G = inner ℝ z (I.dual G) :=
  (ContinuousLinearMap.adjoint_inner_right (I.root : E →L[ℝ] E) z G).symm

/-- The score equation. The center of the limit law solves it on the local scale. -/
theorem map_root_dual_eq (I : Information E) (G : E) : I.map (I.root (I.dual G)) = G :=
    I.root_spec.adjoint_toContinuousLinearMap_eq G

theorem chart_sub_eq_root_dual {s : ℝ} (hs : 0 < s) (θ : E) (I : Information E) (G z : E) :
    s • (chart θ s I G z-θ) = I.root (I.dual G+z) := by
  rw [chart,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]

theorem quadratic_eq {s : ℝ} (hs : 0 < s) (θ : E) (I : Information E) (G z : E) :
    quadratic θ s I G (chart θ s I G z) = ‖I.dual G‖^2/2-‖z‖^2/2 := by
  rw [quadratic,chart_sub_eq_root_dual hs,root_square_eq,root_score_eq,inner_add_left,
      real_inner_self_eq_norm_sq,norm_add_sq_real,real_inner_comm z]
  ring

theorem sq_norm_dual_le_sq_div {I : Information E} {c U : ℝ} (hc : 0 < c) (hI : I.Floor c) {G : E}
    (hG : ‖G‖ ≤ U) : ‖I.dual G‖^2 ≤ U^2/c := by
  have h₁ := hI (I.root (I.dual G))
  rw [root_square_eq] at h₁
  have h₂ : ‖I.dual G‖^2 ≤ ‖I.root (I.dual G)‖*‖G‖ := by
    rw [← real_inner_self_eq_norm_sq,← root_score_eq]
    exact real_inner_le_norm _ _
  have h₃ : ‖G‖^2 ≤ U^2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
  rw [le_div_iff₀ hc]
  nlinarith [sq_nonneg (c*‖I.root (I.dual G)‖-‖G‖)]

omit [FiniteDimensional ℝ E] in
theorem weight_nonneg (θ : E) (s : ℝ) (t : E) : 0 ≤ weight θ s t := by unfold weight; positivity
omit [FiniteDimensional ℝ E] in
theorem one_le_weight (θ : E) (s : ℝ) (t : E) : 1 ≤ weight θ s t := le_add_of_nonneg_right (sq_nonneg _)

theorem weight_cap_le {I : Information E} {c U s : ℝ} (hc : 0 < c) (hI : I.Floor c) {G : E}
    (hG : ‖G‖ ≤ U) (hs : 0 < s) (θ z : E) :
    c/8*weight θ s (chart θ s I G z) ≤ (c/8+U^2/(4*c))+‖z‖^2/4 := by
  have h₁ := hI (I.root (I.dual G+z))
  rw [root_square_eq] at h₁
  have h₂ := sq_norm_dual_le_sq_div hc hI hG
  have h₃ := parallelogram_law_with_norm ℝ (I.dual G) z
  rw [weight,chart_sub_eq_root_dual hs,show U^2/(4*c) = (U^2/c)/4 by ring]
  nlinarith [sq_nonneg ‖I.dual G-z‖]

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
@[fun_prop]
theorem weight_measurable (θ : E) (s : ℝ) : Measurable (weight θ s) := by
  have h : Continuous (weight θ s) := by unfold weight; fun_prop
  exact h.measurable

omit [FiniteDimensional ℝ E] in
@[fun_prop]
theorem quadratic_measurable (θ : E) (s : ℝ) (I : Information E) (G : E) : Measurable (quadratic θ s I G) := by
  have h : Continuous (quadratic θ s I G) := by unfold quadratic; fun_prop
  exact h.measurable

theorem chart_measurable (θ : E) (s : ℝ) (I : Information E) : Measurable fun p : E × E => chart θ s I p.1 p.2 := by
  have h : Continuous fun p : E × E => chart θ s I p.1 p.2 := by unfold chart Information.dual; fun_prop
  exact h.measurable

/-- The limit law for the parameter itself. For the information `M` it has mean `θ + s⁻¹ M⁻¹ G` and covariance `(s² M)⁻¹`. -/
def target (θ : E) (s : ℝ) (I : Information E) (G : E) : Measure E := (stdGaussian E).map (chart θ s I G)

instance isProbabilityMeasure_target (θ : E) (s : ℝ) (I : Information E) (G : E) :
    IsProbabilityMeasure (target θ s I G) :=
  (Measure.isProbabilityMeasure_map_iff ((chart_measurable θ s I).comp measurable_prodMk_left).aemeasurable).mpr inferInstance

/-- The limit law has a density proportional to the exponential of the quadratic expansion. -/
theorem exists_target_eq_withDensity_volume {s : ℝ} (hs : 0 < s) (θ : E) (I : Information E) (G : E)
    :
    ∃ C : ℝ, 0 < C ∧ target θ s I G = volume.withDensity fun t => ENNReal.ofReal C*tilt (quadratic θ s I G t) := by
  have hd : LinearMap.det (I.root.toLinearEquiv : E →ₗ[ℝ] E) ≠ 0 := I.root.toLinearEquiv.isUnit_det'.ne_zero
  let a := |(LinearMap.det (I.root.toLinearEquiv : E →ₗ[ℝ] E))⁻¹|
  have ha : 0 < a := abs_pos.mpr (inv_ne_zero hd)
  have h₁ : (volume : Measure E).map I.root = ENNReal.ofReal a • volume := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E) hd
  let b := |(s⁻¹^Module.finrank ℝ E)⁻¹|
  have hb : 0 < b := abs_pos.mpr (inv_ne_zero (pow_ne_zero _ (inv_pos.mpr hs).ne'))
  have h₂ : (volume : Measure E).map (s⁻¹ • ·) = ENNReal.ofReal b • volume := Measure.map_addHaar_smul volume (inv_pos.mpr hs).ne'
  have hm : Measurable (chart θ s I G) := (chart_measurable θ s I).comp measurable_prodMk_left
  have hr : Measurable I.root := I.root.continuous.measurable
  have h₃ : (volume : Measure E).map (chart θ s I G) = ENNReal.ofReal (a*b) • volume := by
    rw [show chart θ s I G = (θ+·) ∘ (s⁻¹ • ·) ∘ I.root ∘ (I.dual G+·) from rfl,
      ← Measure.map_map (measurable_const_add θ) (by fun_prop),← Measure.map_map (measurable_const_smul s⁻¹) (by fun_prop),
      ← Measure.map_map hr (measurable_const_add _),map_add_left_eq_self (volume : Measure E),h₁,Measure.map_smul,h₂,Measure.map_smul,Measure.map_smul,map_add_left_eq_self (volume : Measure E),
      smul_smul,ENNReal.ofReal_mul ha.le]
    all_goals fun_prop
  let C := exp (-(‖I.dual G‖^2/2))/constant E
  have hN := constant_pos (E := E)
  have hC : 0 < C := by positivity
  refine ⟨C*(a*b),by positivity,?_⟩
  have hf : Measurable fun t => ENNReal.ofReal C*tilt (quadratic θ s I G t) := by unfold tilt; fun_prop
  have h₄ : stdGaussian E = volume.withDensity ((fun t => ENNReal.ofReal C*tilt (quadratic θ s I G t)) ∘ chart θ s I G) := by
    rw [stdGaussian_eq_withDensity_volume E]
    congr 1
    funext z
    rw [Function.comp_apply,quadratic_eq hs,tilt,← ENNReal.ofReal_mul hC.le]
    congr 1
    rw [div_mul_eq_mul_div,← exp_add]
    congr 2
    ring
  ext B hB
  rw [target,h₄,Measure.map_apply hm hB,withDensity_apply _ (hm hB),withDensity_apply _ hB,
    show (∫⁻ z in chart θ s I G ⁻¹' B, ((fun t => ENNReal.ofReal C*tilt (quadratic θ s I G t)) ∘ chart θ s I G) z) =
      ∫⁻ t in B, ENNReal.ofReal C*tilt (quadratic θ s I G t) ∂(volume : Measure E).map (chart θ s I G) from (setLIntegral_map hB hf hm).symm,h₃,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul _ hf]
  refine lintegral_congr fun t => ?_
  rw [← mul_assoc,mul_comm C,ENNReal.ofReal_mul (by positivity : 0 ≤ a*b),ENNReal.ofReal_mul ha.le]

theorem integrable_exp_sq_norm_div : Integrable (fun z : E => exp (‖z‖^2/4)) (stdGaussian E) := by
  have hN := constant_pos (E := E)
  have hf : Measurable fun x : E => exp (-(1/2 : ℝ)*‖x‖^2)/constant E := by fun_prop
  rw [stdGaussian_eq_withDensity_volume E,
      integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h : Integrable fun x : E => exp (-(1/4 : ℝ)*‖x‖^2) := by
    by_contra h
    have h₁ := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1/4) (by norm_num)
    rw [integral_undef h] at h₁
    exact (rpow_pos_of_pos (by positivity) _).ne h₁
  refine (h.div_const (constant E)).congr (.of_forall fun x => ?_)
  change exp _/_ = (ENNReal.ofReal _).toReal • exp _
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,div_mul_eq_mul_div,← exp_add]
  congr 2
  ring

variable (E) in
def momentBudget (c U : ℝ) : ℝ := exp (c/8+U^2/(4*c))*∫ z, exp (‖z‖^2/4) ∂stdGaussian E

omit [BorelSpace E] in
theorem budget_nonneg (c U : ℝ) : 0 ≤ momentBudget E c U := mul_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le)

theorem target_moment {I : Information E} {c U s : ℝ} (hc : 0 < c) (hI : I.Floor c) {G : E} (hG : ‖G‖ ≤ U) (hs : 0 < s) (θ : E) :
    Integrable (fun t => exp (c/8*weight θ s t)) (target θ s I G) ∧ (∫ t, exp (c/8*weight θ s t) ∂target θ s I G) ≤ momentBudget E c U := by
  have hf : Measurable (chart θ s I G) := (chart_measurable θ s I).comp measurable_prodMk_left
  have hg : Measurable fun t => exp (c/8*weight θ s t) := by fun_prop
  have he (z) : exp (c/8*weight θ s (chart θ s I G z)) ≤ exp (c/8+U^2/(4*c))*exp (‖z‖^2/4) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (weight_cap_le hc hI hG hs θ z)
  have hu := (integrable_exp_sq_norm_div (E := E)).const_mul (exp (c/8+U^2/(4*c)))
  have hi : Integrable (fun z => exp (c/8*weight θ s (chart θ s I G z))) (stdGaussian E) :=
    hu.mono' (hg.comp hf).aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact he z)
  rw [target,integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable,integral_map hf.aemeasurable hg.aestronglyMeasurable]
  refine ⟨hi,(integral_mono hi hu he).trans_eq ?_⟩
  rw [integral_const_mul,momentBudget]

theorem measureReal_target_le_momentBudget {I : Information E} {c U s : ℝ} (hc : 0 < c)
    (hI : I.Floor c) {G : E} (hG : ‖G‖ ≤ U) (hs : 0 < s) (θ : E)
    {B : Set E} {r : ℝ} (hr : ∀ t ∉ B, r ≤ weight θ s t) : (target θ s I G).real Bᶜ ≤ momentBudget E c U/exp (c/8*r) := by
  obtain ⟨hi,he⟩ := target_moment hc hI hG hs θ
  let A := {t | exp (c/8*r) ≤ exp (c/8*weight θ s t)}
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have hh : Bᶜ ⊆ A := fun t ht => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr t ht) (by positivity))
  have hl : (∫ _ in A, exp (c/8*r) ∂target θ s I G) ≤ ∫ t in A, exp (c/8*weight θ s t) ∂target θ s I G :=
    setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hA fun _ h => h
  rw [setIntegral_const,smul_eq_mul] at hl
  exact (measureReal_mono hh).trans ((le_div_iff₀ (exp_pos _)).mpr
    (hl.trans ((setIntegral_le_integral hi (ae_of_all _ fun _ => (exp_pos _).le)).trans he)))

variable {X : Type*} [MeasurableSpace X]

/-- The limit law as a kernel in the data. -/
def comparison (θ : E) (s : ℝ) (I : Information E) {Z : X → E} (hz : Measurable Z) : Kernel X E where
  toFun x := target θ s I (Z x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hf : Measurable fun p : X × E => chart θ s I (Z p.1) p.2 := (chart_measurable θ s I).comp ((hz.comp measurable_fst).prodMk measurable_snd)
    have h (x : X) : target θ s I (Z x) B = stdGaussian E (Prod.mk x ⁻¹' ((fun p : X × E => chart θ s I (Z p.1) p.2) ⁻¹' B)) :=
      Measure.map_apply (hf.comp measurable_prodMk_left) hB
    simp only [h]
    exact measurable_measure_prodMk_left (hf hB)

instance isMarkovKernel_comparison (θ : E) (s : ℝ) (I : Information E) {Z : X → E}
    (hz : Measurable Z) : IsMarkovKernel (comparison θ s I hz) :=
  ⟨fun x => isProbabilityMeasure_target θ s I (Z x)⟩

theorem comparison_apply (θ : E) (s : ℝ) (I : Information E) {Z : X → E} (hz : Measurable Z) (x : X) :
    comparison θ s I hz x = target θ s I (Z x) := rfl

end NonparametricBayes.LocalAsymptoticNormality.Vector
end
