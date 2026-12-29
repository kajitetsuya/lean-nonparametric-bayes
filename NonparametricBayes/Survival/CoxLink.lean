/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxTheorem
public import NonparametricBayes.Survival.CoxDensity
public import NonparametricBayes.Survival.CoxJumps
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # The posterior law in the proportional hazard model with a smooth intensity
GV (2017), Section 13.6.2, p. 427. Theorem 13.32 gives the posterior law of the regression coefficient and of the cumulative hazard function. For an intensity s⁻¹q(x,s) ds α(dx) with no fixed jump times, and for data with distinct failure times in [a,b], the likelihood of the coefficient is the function `CoxDensity.density`, the jump at the failure time of observation i has the law `CoxJumps.riskJump`, and the intensity of the Poisson part is multiplied by (1-s)^R(x), where R(x) is the total relative risk at time x.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.CoxLink
open HazardMoments hiding moment
open CoxFormulas hiding norming
open JumpMoments CoxFactors CoxNorming CoxBounds PartialLikelihood CoxDensity CoxJumps SmoothPrior HazardMarks SurvivalWeights SurvivalDraw CensoredData FinitePoisson PoissonTilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The relative risk of observation i, as a function of the coefficient and of the covariates. -/
def rate (i : Fin n) (p : E × (Fin n → E)) : ℝ≥0 := ⟨Real.exp (inner ℝ p.1 (p.2 i)),(Real.exp_pos _).le⟩

theorem measurable_rate [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (i : Fin n) : Measurable (rate (E := E) i) := by
  have h₁ : Measurable fun p : E × (Fin n → E) => p.2 i := (measurable_pi_apply i).comp measurable_snd
  have h₂ : Measurable fun p : E × (Fin n → E) => (inner ℝ p.1 (p.2 i) : ℝ) := Measurable.inner measurable_fst h₁
  have h₃ : rate (E := E) i = fun p => (Real.exp (inner ℝ p.1 (p.2 i))).toNNReal :=
    funext fun p => (Real.toNNReal_of_nonneg (Real.exp_pos _).le).symm
  rw [h₃]
  exact (Real.measurable_exp.comp h₂).real_toNNReal

variable {d : Fin n → ℝ × Bool} {Z : Fin n → E}

theorem total_eq (β : E) (x : ℝ) : total d Z β x = ∑ i, if x ≤ (d i).1 then rel Z β i else 0 := by
  classical
  rw [total,risk,Finset.sum_filter]

theorem total_nonneg (β : E) (x : ℝ) : 0 ≤ total d Z β x := Finset.sum_nonneg fun i _ => (rel_pos Z β i).le

theorem total_le (β : E) (x : ℝ) : total d Z β x ≤ ∑ i, rel Z β i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (rel_pos Z β i).le

/-- At a time that is not a failure time, the product of the survival factors is a power with the total relative risk. -/
theorem survivalWeight_eq (β : E) {x s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : ∀ i, x ≠ (d i).1) :
    survivalWeight rate d (β,Z) (x,s) = (1-s)^total d Z β x := by
  classical
  have p₁ : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  rw [total_eq,Real.rpow_sum_of_nonneg p₁ fun i _ => by split_ifs <;> first | exact (rel_pos Z β i).le | exact le_rfl]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h₁ : AtRisk (d i) x ↔ x ≤ (d i).1 := ⟨fun h => h.elim le_of_lt fun h => h.1.le,fun h => Or.inl (lt_of_le_of_ne h (hx i))⟩
  by_cases h : x ≤ (d i).1
  · rw [ite_eq_left h]
    exact ite_eq_left (h₁.mpr h)
  · rw [ite_eq_right h,Real.rpow_zero]
    exact ite_eq_right fun h' => h (h₁.mp h')

/-- The likelihood of the jump at a failure time. -/
theorem jumpWeight_eq (hd : ∀ i j, (d i).2 = true → (d j).2 = true → (d i).1 = (d j).1 → i = j)
    (β : E) {i : Fin n} (hi : (d i).2 = true) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    jumpWeight rate d (β,Z) ((d i).1,s) = (1-(1-s)^rel Z β i)*(1-s)^(total d Z β (d i).1-rel Z β i) := by
  classical
  have p₁ : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have h₁ (j : Fin n) : AtRisk (d j) (d i).1 ↔ (d i).1 ≤ (d j).1 ∧ j ≠ i := by
    constructor
    · rintro (h | h)
      · exact ⟨h.le,fun h' => by rw [h'] at h; exact lt_irrefl _ h⟩
      · exact ⟨h.1.le,fun h' => by rw [h',hi] at h; exact Bool.noConfusion h.2⟩
    · rintro ⟨h,h'⟩
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h,?_⟩
        by_contra h₂
        exact h' (hd j i (Bool.eq_true_of_not_eq_false h₂) hi h.symm)
  have h₂ : total d Z β (d i).1-rel Z β i = ∑ j, if AtRisk (d j) (d i).1 then rel Z β j else 0 := by
    have h₃ : rel Z β i = ∑ j, if j = i then rel Z β j else 0 := by rw [Finset.sum_ite_eq' Finset.univ i (rel Z β),ite_eq_left (Finset.mem_univ i)]
    rw [total_eq,sub_eq_iff_eq_add]
    conv_rhs => rw [h₃]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · have h₄ : ¬AtRisk (d j) (d i).1 := fun h => ((h₁ j).mp h).2 hj
      rw [ite_eq_right h₄,ite_eq_left hj,zero_add,hj,ite_eq_left le_rfl]
    · rw [ite_eq_right hj,add_zero]
      by_cases h : (d i).1 ≤ (d j).1
      · rw [ite_eq_left h,ite_eq_left ((h₁ j).mpr ⟨h,hj⟩)]
      · rw [ite_eq_right h,ite_eq_right fun h' => h ((h₁ j).mp h').1]
  have h₅ : survivalWeight rate d (β,Z) ((d i).1,s) = (1-s)^(total d Z β (d i).1-rel Z β i) := by
    rw [h₂,Real.rpow_sum_of_nonneg p₁ fun j _ => by split_ifs <;> first | exact (rel_pos Z β j).le | exact le_rfl]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : AtRisk (d j) (d i).1
    · exact (ite_eq_left h).trans (congrArg (fun y => (1-s)^y) (ite_eq_left h).symm)
    · exact (ite_eq_right h).trans ((Real.rpow_zero _).symm.trans (congrArg (fun y => (1-s)^y) (ite_eq_right h).symm))
  have h₆ : (∏ j, if (d j).2 = true ∧ (d j).1 = (d i).1 then 1-(1-s)^(rate j (β,Z) : ℝ) else 1) = 1-(1-s)^rel Z β i := by
    rw [Finset.prod_eq_single i (fun j _ hj => ite_eq_right fun h => hj (hd j i h.1 hi h.2)) fun h => absurd (Finset.mem_univ i) h]
    exact ite_eq_left ⟨hi,rfl⟩
  rw [jumpWeight,h₅]
  congr 1

section Integrals
variable {q : ℝ → ℝ} {w R : ℝ}

theorem weight_nonneg_and_weight_le_one_add (hw : 0 ≤ w) (hR : w ≤ R) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : 0 ≤ weight w R s ∧ weight w R s ≤ 1+w := by
  have p₁ := sub_pos.mpr hs.2
  have h₁ := ratio_nonneg hw hs
  have h₂ : (1-s)^(R-w) ≤ 1 := Real.rpow_le_one p₁.le (by linarith [hs.1]) (sub_nonneg.mpr hR)
  exact ⟨mul_nonneg (Real.rpow_nonneg p₁.le _) h₁,(mul_le_of_le_one_left h₁ h₂).trans (ratio_le hw hs)⟩

theorem integrableOn_weight_mul (hq : Measurable q) (hi : IntegrableOn q (Ioo 0 1)) (hw : 0 ≤ w)
    (hR : w ≤ R) : IntegrableOn (fun s => weight w R s*q s) (Ioo 0 1) := by
  have m₁ : Measurable fun s : ℝ => CoxFactors.ratio w s := (measurable_const.sub ((measurable_const.sub measurable_id).pow_const w)).div measurable_id
  have m₂ : Measurable fun s : ℝ => weight w R s := ((measurable_const.sub measurable_id).pow_const (R-w)).mul m₁
  refine Integrable.mono' (hi.norm.const_mul (1+w)) (m₂.mul hq).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => ?_))
  obtain ⟨h₁,h₂⟩ := weight_nonneg_and_weight_le_one_add hw hR hs
  rw [norm_mul,Real.norm_eq_abs (weight w R s),abs_of_nonneg h₁]
  exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)

/-- The norming constant of a jump, for an integrable function q and any number at risk. -/
theorem lintegral_norming (hq : Measurable q) (h₀ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hi : IntegrableOn q (Ioo 0 1)) (hw : 0 ≤ w) (hR : w ≤ R) :
    ∫⁻ s, CoxJumps.likelihood w R s ∂volume.withDensity (sizeDensity q) = ENNReal.ofReal (norming q w R) := by
  have h₁ : (fun s => sizeDensity q s*CoxJumps.likelihood w R s) = (Ioo (0 : ℝ) 1).indicator fun s => ENNReal.ofReal (weight w R s*q s) := by
    funext s
    rw [sizeDensity_mul_likelihood_eq_weighted h₀ s,weighted]
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hs,indicator_of_mem hs,failed,CoxNorming.weight,add_sub_cancel_right,mul_assoc]
    · rw [indicator_of_notMem hs,indicator_of_notMem hs]
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_sizeDensity hq) (measurable_likelihood w R)]
  change ∫⁻ s, sizeDensity q s*CoxJumps.likelihood w R s = _
  rw [h₁,lintegral_indicator measurableSet_Ioo,norming_eq,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_weight_mul hq hi hw hR)]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ fun s hs => mul_nonneg (weight_nonneg_and_weight_le_one_add hw hR hs).1
        (h₀ s hs))

/-- The mean of 1-(1-s)^R under the intensity of the sizes. -/
theorem lintegral_cost (h₀ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hi : IntegrableOn q (Ioo 0 1)) (hR : 0 ≤ R) :
    ∫⁻ s, sizeDensity q s*ENNReal.ofReal (1-(1-s)^R) = ENNReal.ofReal (cost q R) := by
  have h₁ : (fun s => sizeDensity q s*ENNReal.ofReal (1-(1-s)^R)) = (Ioo (0 : ℝ) 1).indicator fun s => ENNReal.ofReal (CoxFactors.ratio R s*q s) := by
    funext s
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [sizeDensity,indicator_of_mem hs,indicator_of_mem hs,← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hs.1.le) (h₀ s hs)),CoxFactors.ratio]
      congr 1
      ring
    · rw [sizeDensity,indicator_of_notMem hs,indicator_of_notMem hs,zero_mul]
  rw [h₁,lintegral_indicator measurableSet_Ioo,cost,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_ratio_mul hi hR)]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => mul_nonneg (ratio_nonneg hR hs) (h₀ s hs))

theorem cost_le (h₀ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q s) (hi : IntegrableOn q (Ioo 0 1)) (hR : 0 ≤ R) :
    cost q R ≤ (1+R)*∫ s in Ioo (0 : ℝ) 1, q s := by
  rw [cost,← integral_const_mul (1+R)]
  exact setIntegral_mono_on (integrableOn_ratio_mul hi hR) (hi.const_mul (1+R)) measurableSet_Ioo
      fun s hs => mul_le_mul_of_nonneg_right (ratio_le hR hs) (h₀ s hs)

end Integrals

variable [MeasurableSpace E] [BorelSpace E] {α : Measure ℝ} [SigmaFinite α] {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {a b l A B C γ κ : ℝ}

omit [SigmaFinite α] in
theorem integrable_poisson (h : Intensity α q q₀ a b l A B C γ κ) (β : E) : Integrable (fun x => cost (q x) (total d Z β x)) (α.restrict (Iic b)) := by
  have : IsFiniteMeasure (α.restrict (Iic b)) := ⟨by rw [Measure.restrict_apply_univ]; exact h.mass.lt_top⟩
  have m₀ : Measurable fun x : ℝ => (β,x) := measurable_const.prodMk measurable_id
  have m₁ : Measurable fun x => total d Z β x := Measurable.comp (g := fun p : E × ℝ => total d Z p.1 p.2) (f := fun x : ℝ => (β,x)) (measurable_total d Z) m₀
  have m₃ : Measurable fun x => cost (q x) (total d Z β x) := Measurable.comp (g := fun p : ℝ × ℝ => cost (q p.1) p.2) (f := fun x : ℝ => (x,total d Z β x)) (measurable_cost h.measurable) (measurable_id.prodMk m₁)
  refine Integrable.of_bound m₃.aestronglyMeasurable ((1+∑ i, rel Z β i)*B) (h.ae_mem.mono fun x hx => ?_)
  have h₁ := total_nonneg (d := d) (Z := Z) β x
  have h₂ := total_le (d := d) (Z := Z) β x
  rw [Real.norm_eq_abs,abs_of_nonneg (cost_nonneg (h.nonneg x) h₁)]
  refine (cost_le (h.nonneg x) (h.integrable x hx) h₁).trans ?_
  exact mul_le_mul (by linarith) (h.integral_le x hx) (setIntegral_nonneg measurableSet_Ioo (h.nonneg x)) (by linarith)

/-- The updated intensity of the Poisson part, for a given coefficient. -/
def updated (α : Measure ℝ) [SigmaFinite α] (q : ℝ → ℝ → ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) : Measure (ℝ × ℝ) := (α ⊗ₘ sizeKernel q).withDensity fun z => ENNReal.ofReal ((1-z.2)^total d Z β z.1)

instance (β : E) : SFinite (updated α q d Z β) := by unfold updated; infer_instance

omit [SigmaFinite α] [MeasurableSpace E] [BorelSpace E] in
theorem time_ne [SFinite α] [NullSingletonClass α] (d : Fin n → ℝ × Bool) : ∀ᵐ z ∂(α ⊗ₘ sizeKernel q), ∀ i, z.1 ≠ (d i).1 :=
  ae_all_iff.mpr fun i => measure_eq_zero_iff_ae_notMem.mp
      (SurvivalPosterior.measure_compProd_eq_zero (d i).1)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The intensity of the posterior in Theorem 13.32. -/
theorem updated_eq [NullSingletonClass α] (hq : Measurable (Function.uncurry q)) (β : E) : ((α ⊗ₘ sizeKernel q).withDensity fun z => ENNReal.ofReal (survivalWeight rate d (β,Z) z)) = updated α q d Z β := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_intensity_unit_mem_Icc α hq,time_ne (α := α) (q := q) d] with z hz hz'
  exact congrArg ENNReal.ofReal (survivalWeight_eq β hz hz')

omit [MeasurableSpace E] [BorelSpace E] in
/-- The law of the jump at a failure time in Theorem 13.32. -/
theorem jump_eq (hq : Measurable (Function.uncurry q)) (hd : ∀ i j, (d i).2 = true → (d j).2 = true → (d i).1 = (d j).1 → i = j) (β : E) (y₀ : ℝ) {i : Fin n} (hi : (d i).2 = true) :
    proportional (sizeKernel q (d i).1) (fun s => ENNReal.ofReal (jumpWeight rate d (β,Z) ((d i).1,s))) y₀ = riskJump (q (d i).1) y₀ (rel Z β i) (total d Z β (d i).1) := by
  have h₁ :=
      proportional_congr (w' := CoxJumps.likelihood (rel Z β i) (total d Z β (d i).1))
        ((ae_sizeKernel_unit_mem_Icc hq (d i).1).mono fun s hs => congrArg ENNReal.ofReal
          (jumpWeight_eq hd β hi hs)) y₀
  rw [h₁,sizeKernel_apply hq,riskJump]

/-- The Poisson factor of the likelihood. -/
theorem expNeg_eq [NullSingletonClass α] (h : Intensity α q q₀ a b l A B C γ κ)
    (ht : ∀ i, (d i).1 ≤ b) (β : E) : expNeg (meanHazard rate (α ⊗ₘ sizeKernel q) d (β,Z)) =
      ENNReal.ofReal (Real.exp (-poisson α q b d Z β)) := by
  have hν := ae_intensity_unit_mem_Icc α h.measurable
  have m₀ : Measurable fun z : ℝ × ℝ => (β,z.1) := measurable_const.prodMk measurable_fst
  have m₁ : Measurable fun z : ℝ × ℝ => total d Z β z.1 := Measurable.comp (g := fun p : E × ℝ => total d Z p.1 p.2) (f := fun z : ℝ × ℝ => (β,z.1)) (measurable_total d Z) m₀
  have m₂ : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (1-(1-z.2)^total d Z β z.1) := (measurable_const.sub ((measurable_const.sub measurable_snd).pow m₁)).ennreal_ofReal
  have h₁ : exponent (α ⊗ₘ sizeKernel q) (fun z => riskSum (scaledJump rate) ((d,(β,Z)),z)) = ∫⁻ z, ENNReal.ofReal (1-(1-z.2)^total d Z β z.1) ∂(α ⊗ₘ sizeKernel q) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hν,time_ne (α := α) (q := q) d] with z hz hz'
    have h₂ : expNeg (riskSum (scaledJump rate) ((d,(β,Z)),z)) =
        ENNReal.ofReal ((1-z.2)^total d Z β z.1) :=
          (tilt_eq rate d (β,Z) hz).trans (congrArg ENNReal.ofReal (survivalWeight_eq β hz hz'))
    rw [h₂,ENNReal.ofReal_sub _ (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _),ENNReal.ofReal_one]
  have h₃ : ∀ᵐ x ∂α, ∫⁻ s, SmoothPrior.density q (x,s)*ENNReal.ofReal (1-(1-s)^total d Z β x) = (Iic b).indicator (fun x => ENNReal.ofReal (cost (q x) (total d Z β x))) x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h.start] with x hx
    by_cases hb : x ≤ b
    · rw [indicator_of_mem (s := Iic b) hb]
      exact lintegral_cost (h.nonneg x) (h.integrable x ⟨not_lt.mp hx,hb⟩) (total_nonneg β x)
    · rw [indicator_of_notMem (s := Iic b) hb]
      have h₄ : total d Z β x = 0 := by
        rw [total_eq]
        exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h' => hb (h'.trans (ht i))
      simp only [h₄,Real.rpow_zero,sub_self,ENNReal.ofReal_zero,mul_zero,lintegral_zero]
  rw [← exponent_eq_meanHazard rate _ hν SurvivalPosterior.measure_compProd_eq_zero d (β,Z),h₁,
      lintegral_intensity α h.measurable m₂,lintegral_congr_ae h₃,lintegral_indicator
        measurableSet_Iic,← ofReal_integral_eq_lintegral_ofReal (integrable_poisson h β)
          (ae_of_all _ fun x => cost_nonneg (h.nonneg x) (total_nonneg β x))]
  exact expNeg_ofReal (h.poisson_nonneg β)

/-- The likelihood of the coefficient in Theorem 13.32 is the function `CoxDensity.density`. -/
theorem likelihood_eq [NullSingletonClass α] {J : Type*} [IsEmpty J] (τ : J → ℝ) (Q : J → Measure ℝ) (h : Intensity α q q₀ a b l A B C γ κ) (ht : ∀ i, (d i).1 ∈ Icc a b) (hd : ∀ i j, (d i).2 = true → (d j).2 = true → (d i).1 = (d j).1 → i = j) (β : E) :
    CoxTheorem.likelihood rate τ Q (sizeKernel q) (α ⊗ₘ sizeKernel q) Z d β = ENNReal.ofReal (CoxDensity.density α q b d Z β) := by
  classical
  have h₁ : (⨅ K : Finset J, ∏ j ∈ K, CoxFormulas.norming rate (Q j) d (β,Z) (τ j)) = 1 := by
    have h₂ (K : Finset J) : ∏ j ∈ K, CoxFormulas.norming rate (Q j) d (β,Z) (τ j) = 1 := Finset.prod_eq_one fun j _ => isEmptyElim j
    simp only [h₂]
    exact ciInf_const
  have h₃ : (Finset.univ.filter fun i => Fresh τ d i) = fails d := by
    ext i
    rw [mem_fails_iff_snd_eq_true,Finset.mem_filter]
    exact ⟨fun h' => h'.2.1,fun h' => ⟨Finset.mem_univ i,h',fun j => isEmptyElim j,fun j hj hj' => hj.ne (hd j i hj'.1 h' hj'.2)⟩⟩
  have h₄ : ∀ i ∈ fails d, CoxFormulas.norming rate (sizeKernel q (d i).1) d (β,Z) (d i).1 = ENNReal.ofReal (CoxNorming.norming (q (d i).1) (rel Z β i) (total d Z β (d i).1)) := fun i hi => by
    have hx : Measurable (q (d i).1) := h.measurable.comp measurable_prodMk_left
    rw [← lintegral_norming hx (h.nonneg _) (h.integrable _ (ht i)) (rel_pos Z β i).le (rel_le_total d Z β i),← sizeKernel_apply h.measurable]
    exact lintegral_congr_ae
        ((ae_sizeKernel_unit_mem_Icc h.measurable (d i).1).mono fun s hs => congrArg ENNReal.ofReal
          (jumpWeight_eq hd β ((mem_fails_iff_snd_eq_true d).mp hi) hs))
  rw [CoxTheorem.likelihood,h₁,one_mul,expNeg_eq h (fun i => (ht i).2) β,CoxDensity.density,
      ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.ofReal_prod_of_nonneg fun i _ =>
        CoxBounds.norming_nonneg (h.nonneg _) (rel_pos Z β i).le _]
  congr 1
  refine Eq.trans (Finset.prod_congr ?_ fun _ _ => rfl) (Finset.prod_congr rfl h₄)
  exact Eq.trans (Finset.filter_congr_decidable _ _ _) h₃

end NonparametricBayes.CoxLink
end
