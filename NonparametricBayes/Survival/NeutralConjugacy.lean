/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.NeutralPosterior
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Independence.BoundedContinuousFunction
public import Mathlib.Probability.Independence.Process.Basic

/-! # The posterior of a neutral to the right prior is neutral to the right
GV (2017), Theorem 13.15, p. 409, first assertion. The prior is any neutral to the right prior, and the censoring times are independent with arbitrary laws. For almost all data the posterior is neutral to the right at all times simultaneously. The proof uses the independence at rational times and passes to the limit by right continuity.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction
namespace NonparametricBayes.NeutralConjugacy
open ProductBayes NeutralRight NeutralPosterior

variable {A : Type*} [MeasurableSpace A] {P : A → Measure EReal} (hP : Measurable P)

/-- The past at rational times. -/
def pastQ (P : A → Measure EReal) (q : ℚ) (p : A) (s : {s : ℚ // s ≤ q}) : ℝ≥0∞ := surv P (s : ℚ) p

/-- The future at rational times. -/
def futureQ (P : A → Measure EReal) (q : ℚ) (p : A) (u : {u : ℚ // q < u}) : ℝ≥0∞ := surv P (u : ℚ) p/surv P q p

omit [MeasurableSpace A] in
theorem pastQ_measurable (q : ℚ) : Measurable[pastSpace P q] (pastQ P q) := by
  let _ : MeasurableSpace A := pastSpace P q
  exact Measurable.of_eval fun s => past_measurable (Rat.cast_le.mpr s.2)

omit [MeasurableSpace A] in
theorem futureQ_measurable (q : ℚ) : Measurable[futureSpace P q] (futureQ P q) := by
  let _ : MeasurableSpace A := futureSpace P q
  exact Measurable.of_eval fun u => future_measurable (Rat.cast_lt.mpr u.2)

include hP in
theorem measurable_pastQ (q : ℚ) : Measurable (pastQ P q) := (pastQ_measurable q).mono (pastSpace_le hP q) le_rfl

include hP in
theorem measurable_futureQ (q : ℚ) : Measurable (futureQ P q) := (futureQ_measurable q).mono (futureSpace_le hP q) le_rfl

/-- A countable generating algebra. -/
theorem exists_algebra (X : Type*) [m : MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] : ∃ C : Set (Set X), C.Countable ∧ m = MeasurableSpace.generateFrom C ∧ IsPiSystem C := by
  obtain ⟨b,hb,h⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := X)
  exact ⟨generateSetAlgebra b,countable_generateSetAlgebra hb,by rw [generateFrom_generateSetAlgebra_eq,← h],fun s hs t ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht⟩

/-- Independence given an event follows from countably many identities. -/
theorem indepFun_cond_of_generators {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {C : Set (Set X)} {C' : Set (Set Y)} (h₁ : mX = MeasurableSpace.generateFrom C)
      (h₂ : IsPiSystem C) (h₁' : mY = MeasurableSpace.generateFrom C') (h₂' : IsPiSystem C')
    {μ : Measure A} [IsFiniteMeasure μ] {E : Set A} (hE : MeasurableSet E) {f : A → X} {g : A → Y} (hf : Measurable f) (hg : Measurable g) (h : ∀ B ∈ C, ∀ B' ∈ C', μ (E ∩ (f ⁻¹' B ∩ g ⁻¹' B'))*μ E = μ (E ∩ f ⁻¹' B)*μ (E ∩ g ⁻¹' B')) : IndepFun f g (μ[|E]) := by
  rw [IndepFun_iff_Indep]
  refine IndepSets.indep hf.comap_le hg.comap_le (h₂.comap f) (h₂'.comap g) (by rw [h₁,MeasurableSpace.comap_generateFrom]; rfl) (by rw [h₁',MeasurableSpace.comap_generateFrom]; rfl) ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨B,hB,rfl⟩ ⟨B',hB',rfl⟩
  rw [cond_apply hE,cond_apply hE,cond_apply hE]
  by_cases h₀ : μ E = 0
  · rw [measure_mono_null inter_subset_left h₀,measure_mono_null inter_subset_left h₀,mul_zero,zero_mul]
  exact normalize_mul (ENNReal.inv_mul_cancel h₀ (measure_ne_top μ _)) (h B hB B' hB')

variable [∀ p, IsProbabilityMeasure (P p)] {n : ℕ}

/-- For almost all data the posterior satisfies the independence at all rational times. -/
theorem ae_indepFun_pastQ {π : Measure A} [IsProbabilityMeasure π] (h : Neutral π P)
    (G : Fin n → Measure EReal) [∀ i, IsProbabilityMeasure (G i)]
      {Q : Kernel (Fin n → EReal × Bool) A} [IsMarkovKernel Q]
        (hQ : IsPosterior π (observations hP G) Q) :
    ∀ᵐ d ∂(observations hP G ∘ₘ π), ∀ q : ℚ, IndepFun (pastQ P q) (futureQ P q) ((Q d)[|{p | surv P q p ≠ 0}]) := by
  refine ae_all_iff.mpr fun q => ?_
  obtain ⟨C,hC,h₁,h₂⟩ := exists_algebra ({s : ℚ // s ≤ q} → ℝ≥0∞)
  obtain ⟨C',hC',h₁',h₂'⟩ := exists_algebra ({u : ℚ // q < u} → ℝ≥0∞)
  have h₃ : ∀ᵐ d ∂(observations hP G ∘ₘ π), ∀ B ∈ C, ∀ B' ∈ C', Q d ({p | surv P q p ≠ 0} ∩ (pastQ P q ⁻¹' B ∩ futureQ P q ⁻¹' B'))*Q d {p | surv P q p ≠ 0} = Q d ({p | surv P q p ≠ 0} ∩ pastQ P q ⁻¹' B)*Q d ({p | surv P q p ≠ 0} ∩ futureQ P q ⁻¹' B') := by
    refine (ae_ball_iff hC).mpr fun B hB => (ae_ball_iff hC').mpr fun B' hB' => ?_
    have mB : MeasurableSet B := by rw [h₁]; exact MeasurableSpace.measurableSet_generateFrom hB
    have mB' : MeasurableSet B' := by rw [h₁']; exact MeasurableSpace.measurableSet_generateFrom hB'
    exact ae_measure_setOf_ne_eq hP h G hQ q (pastQ_measurable q mB) (futureQ_measurable q mB')
  filter_upwards [h₃] with d hd
  exact indepFun_cond_of_generators h₁ h₂ h₁' h₂' (measurableSet_alive hP q) (measurable_pastQ hP q)
      (measurable_futureQ hP q) hd

omit [MeasurableSpace A] in
/-- The survival function is right continuous. -/
theorem surv_tendsto {t : ℝ} {v : ℕ → ℝ} (h : ∀ k, t < v k) (hv : Tendsto v atTop (𝓝 t)) (p : A) : Tendsto (fun k => surv P (v k) p) atTop (𝓝 (surv P t p)) := by
  have hv' : Tendsto (fun k => ((v k : ℝ) : EReal)) atTop (𝓝 (t : EReal)) := (continuous_coe_real_ereal.tendsto t).comp hv
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P p) (As := fun k => Ioi ((v k : ℝ) : EReal)) (A := Ioi (t : EReal)) atTop measurableSet_Ioi (fun k => measurableSet_Ioi) (ae_of_all _ fun x => ?_)
  by_cases hx : (t : EReal) < x
  · filter_upwards [hv'.eventually (gt_mem_nhds hx)] with k hk
    exact ⟨fun _ => hx,fun _ => hk⟩
  · exact Eventually.of_forall fun k => ⟨fun hk => lt_trans (EReal.coe_lt_coe_iff.mpr (h k)) hk,fun h' => (hx h').elim⟩

/-- Products of functions of independent variables, given an event. -/
theorem integral_split {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure A} [IsFiniteMeasure μ] {E : Set A} {f : A → X} {g : A → Y} (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g (μ[|E])) {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) :
    (∫ p in E, φ (f p)*ψ (g p) ∂μ)*μ.real E = (∫ p in E, φ (f p) ∂μ)*∫ p in E, ψ (g p) ∂μ := by
  by_cases h₀ : μ E = 0
  · rw [measureReal_def,h₀,Measure.restrict_eq_zero.mpr h₀,integral_zero_measure,integral_zero_measure,zero_mul,zero_mul]
  have h₁ := (h.comp hφ hψ).integral_fun_mul_eq_mul_integral (hφ.comp hf).aestronglyMeasurable (hψ.comp hg).aestronglyMeasurable
  have h₂ : μ.real E ≠ 0 := (measureReal_ne_zero_iff).mpr h₀
  simp only [ProbabilityTheory.cond,integral_smul_measure,Function.comp_apply,ENNReal.toReal_inv,smul_eq_mul,← measureReal_def] at h₁
  field_simp at h₁
  linarith

/-- The converse, with bounded continuous functions. -/
theorem indepFun_cond_of_integrals {I J : Type*} [Finite I] [Finite J] {μ : Measure A}
    [IsFiniteMeasure μ] {E : Set A} {f : A → I → ℝ≥0∞} {g : A → J → ℝ≥0∞} (hf : Measurable f)
      (hg : Measurable g)
    (h : ∀ (φ : (I → ℝ≥0∞) →ᵇ ℝ) (ψ : (J → ℝ≥0∞) →ᵇ ℝ), (∫ p in E, φ (f p)*ψ (g p) ∂μ)*μ.real E = (∫ p in E, φ (f p) ∂μ)*∫ p in E, ψ (g p) ∂μ) : IndepFun f g (μ[|E]) := by
  by_cases h₀ : μ E = 0
  · rw [cond_eq_zero_of_meas_eq_zero h₀]
    exact (IndepFun_iff _ _ _).mpr fun _ _ _ _ => by simp only [FunLike.coe_zero,Pi.zero_apply,mul_zero]
  have := cond_isProbabilityMeasure h₀
  refine pi_indepFun_pi_of_bcf (X := fun i p => f p i) (Y := fun j p => g p j) (fun i => ((measurable_pi_apply i).comp hf).aemeasurable) (fun j => ((measurable_pi_apply j).comp hg).aemeasurable) fun φ ψ => ?_
  have h₁ := h φ ψ
  have h₂ : μ.real E ≠ 0 := (measureReal_ne_zero_iff).mpr h₀
  simp only [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,← measureReal_def]
  field_simp
  linarith

/-- Rational times that decrease to t. -/
theorem exists_rationals (t : ℝ) : ∃ v : ℕ → ℚ, (∀ k, t < v k) ∧ Tendsto (fun k => (v k : ℝ)) atTop (𝓝 t) := by
  obtain ⟨v,-,h₁,h₂⟩ := Real.exists_seq_rat_strictAnti_tendsto t
  exact ⟨v,h₁,h₂⟩

include hP in
/-- Independence at rational times implies independence at all times. -/
theorem neutral_of_rational {μ : Measure A} [IsProbabilityMeasure μ] (h : ∀ q : ℚ, IndepFun (pastQ P q) (futureQ P q) (μ[|{p | surv P q p ≠ 0}])) : Neutral μ P := by
  intro t
  refine IndepFun.process_indepFun_process (X := fun (s : Iic t) p => surv P s p) (Y := fun (u : Ioi t) p => surv P u p/surv P t p) (fun s => measurable_surv hP s) (fun u => (measurable_surv hP u).div (measurable_surv hP t)) fun I J => ?_
  refine indepFun_cond_of_integrals (Measurable.of_eval fun s => measurable_surv hP _)
      (Measurable.of_eval fun u => (measurable_surv hP _).div (measurable_surv hP t)) fun φ ψ => ?_
  obtain ⟨q,hq,hq'⟩ := exists_rationals t
  choose r hr hr' using exists_rationals
  let f (k : ℕ) (p : A) (s : I) : ℝ≥0∞ := surv P (min (r s k) (q k) : ℚ) p
  let g (k : ℕ) (p : A) (u : J) : ℝ≥0∞ := surv P (r u k) p/surv P (q k) p
  let E (k : ℕ) : Set A := {p | surv P (q k) p ≠ 0}
  let E' : Set A := {p | surv P t p ≠ 0}
  have mE (k : ℕ) : MeasurableSet (E k) := measurableSet_alive hP _
  have mE' : MeasurableSet E' := measurableSet_alive hP _
  have mf (k : ℕ) : Measurable (f k) := Measurable.of_eval fun s => measurable_surv hP _
  have mg (k : ℕ) : Measurable (g k) := Measurable.of_eval fun u => (measurable_surv hP _).div (measurable_surv hP _)
  have h₁ : ∀ᶠ k in atTop, ∀ u : J, (q k : ℝ) < (u : Ioi t) := (eventually_all (ι := J)).mpr fun u => hq'.eventually (gt_mem_nhds (u : Ioi t).2)
  have h₂ : ∀ᶠ k in atTop, (∫ p in E k, φ (f k p)*ψ (g k p) ∂μ)*μ.real (E k) = (∫ p in E k, φ (f k p) ∂μ)*∫ p in E k, ψ (g k p) ∂μ := by
    filter_upwards [h₁] with k hk
    let α (x : {s : ℚ // s ≤ q k} → ℝ≥0∞) (s : I) : ℝ≥0∞ := x ⟨min (r s k) (q k),min_le_right _ _⟩
    let β (y : {u : ℚ // q k < u} → ℝ≥0∞) (u : J) : ℝ≥0∞ := y ⟨r u k,Rat.cast_lt (K := ℝ).mp ((hk u).trans (hr _ k))⟩
    have mα : Measurable α := Measurable.of_eval fun s => measurable_pi_apply _
    have mβ : Measurable β := Measurable.of_eval fun u => measurable_pi_apply _
    exact integral_split (measurable_pastQ hP (q k)) (measurable_futureQ hP (q k)) (h (q k)) (φ.continuous.measurable.comp mα) (ψ.continuous.measurable.comp mβ)
  have hS := fun p => surv_tendsto (P := P) hq hq' p
  have hE₁ (p : A) (hp : p ∈ E') : ∀ᶠ k in atTop, p ∈ E k := (hS p).eventually_ne hp
  have hE₂ (p : A) (hp : p ∉ E') (k : ℕ) : p ∉ E k := fun h' => h' (measure_mono_null (Ioi_subset_Ioi (EReal.coe_le_coe_iff.mpr (hq k).le)) (not_not.mp hp))
  have hf (p : A) : Tendsto (fun k => f k p) atTop (𝓝 fun s : I => surv P (s : Iic t) p) := tendsto_pi_nhds.mpr fun s => by
    have h₃ (k : ℕ) : ((s : Iic t) : ℝ) < ((min (r s k) (q k) : ℚ) : ℝ) := by
      rw [Rat.cast_min]
      exact lt_min (hr _ k) (lt_of_le_of_lt (s : Iic t).2 (hq k))
    refine surv_tendsto h₃ ?_ p
    have h₄ := (hr' ((s : Iic t) : ℝ)).min hq'
    rw [min_eq_left (s : Iic t).2] at h₄
    simpa only [Rat.cast_min] using h₄
  have hg (p : A) (hp : p ∈ E') : Tendsto (fun k => g k p) atTop (𝓝 fun u : J => surv P (u : Ioi t) p/surv P t p) := tendsto_pi_nhds.mpr fun u =>
    ENNReal.Tendsto.div (surv_tendsto (hr _) (hr' _) p) (Or.inr hp) (hS p) (Or.inl (measure_ne_top (P p) _))
  have key (F : ℕ → A → ℝ) (F' : A → ℝ) (c : ℝ) (hF : ∀ k, Measurable (F k)) (hc : ∀ k p, ‖F k p‖ ≤ c) (hl : ∀ p ∈ E', Tendsto (fun k => F k p) atTop (𝓝 (F' p))) : Tendsto (fun k => ∫ p in E k, F k p ∂μ) atTop (𝓝 (∫ p in E', F' p ∂μ)) := by
    simp only [← integral_indicator (mE _),← integral_indicator mE']
    refine tendsto_integral_of_dominated_convergence (fun _ => c) (fun k => ((hF k).indicator (mE k)).aestronglyMeasurable) (integrable_const c) (fun k => ae_of_all _ fun p => (norm_indicator_le_norm_self _ _).trans (hc k p)) (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ E'
    · rw [indicator_of_mem hp]
      refine (hl p hp).congr' ?_
      filter_upwards [hE₁ p hp] with k hk
      rw [indicator_of_mem hk]
    · rw [indicator_of_notMem hp]
      refine tendsto_const_nhds.congr fun k => ?_
      rw [indicator_of_notMem (hE₂ p hp k)]
  have mφ (k : ℕ) : Measurable fun p => φ (f k p) := φ.continuous.measurable.comp (mf k)
  have mψ (k : ℕ) : Measurable fun p => ψ (g k p) := ψ.continuous.measurable.comp (mg k)
  have lφ (p : A) := (φ.continuous.tendsto _).comp (hf p)
  have lψ (p : A) (hp : p ∈ E') := (ψ.continuous.tendsto _).comp (hg p hp)
  have a₁ := key (fun k p => φ (f k p)*ψ (g k p)) (fun p => φ (fun s : I => surv P (s : Iic t) p)*ψ fun u : J => surv P (u : Ioi t) p/surv P t p) (‖φ‖*‖ψ‖) (fun k => (mφ k).mul (mψ k)) (fun k p => by
    rw [norm_mul]
    exact mul_le_mul (φ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)) fun p hp => (lφ p).mul (lψ p hp)
  have a₂ := key (fun k p => φ (f k p)) (fun p => φ fun s : I => surv P (s : Iic t) p) ‖φ‖ mφ (fun k p => φ.norm_coe_le_norm _) fun p _ => lφ p
  have a₃ := key (fun k p => ψ (g k p)) (fun p => ψ fun u : J => surv P (u : Ioi t) p/surv P t p) ‖ψ‖ mψ (fun k p => ψ.norm_coe_le_norm _) lψ
  have a₄ : Tendsto (fun k => μ.real (E k)) atTop (𝓝 (μ.real E')) := by
    have h₅ := key (fun _ _ => 1) (fun _ => 1) 1 (fun _ => measurable_const) (fun _ _ => norm_one.le) fun _ _ => tendsto_const_nhds
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using h₅
  exact tendsto_nhds_unique ((a₁.mul a₄).congr' h₂) (a₂.mul a₃)

/-- Conjugacy of the neutral to the right priors: for almost all data the posterior is neutral to the right. GV Theorem 13.15, first assertion. -/
theorem neutral_conjugacy {π : Measure A} [IsProbabilityMeasure π] (h : Neutral π P) (G : Fin n → Measure EReal) [∀ i, IsProbabilityMeasure (G i)] {Q : Kernel (Fin n → EReal × Bool) A} [IsMarkovKernel Q] (hQ : IsPosterior π (observations hP G) Q) :
    ∀ᵐ d ∂(observations hP G ∘ₘ π), Neutral (Q d) P :=
      (ae_indepFun_pastQ hP h G hQ).mono fun _ hd => neutral_of_rational hP hd

end NonparametricBayes.NeutralConjugacy
