/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.ProductBayes
public import NonparametricBayes.Posterior.FiniteExperiment
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.ConditionalProbability

/-! # Neutral to the right priors and right censored data
GV (2017), Definition 13.7, p. 404, and Theorem 13.15, p. 409. A random survival function S is neutral to the right if for every t, given S(t) > 0, the values S(s) for s ≤ t are independent of the ratios S(u)/S(t) for u > t. If S(t) is positive almost surely for all t and there is no mass below zero, then this is the independence of the ratios S(t_j)/S(t_{j-1}) for every partition of [0,∞). The condition S(t) > 0 gives a meaning to the ratios if S can reach zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.NeutralRight
open ProductBayes

variable {A : Type*} [MeasurableSpace A]

/-- The survival function of the random law. -/
def surv (P : A → Measure EReal) (t : ℝ) (p : A) : ℝ≥0∞ := P p (Ioi (t : EReal))

/-- The survival function up to time t. -/
def past (P : A → Measure EReal) (t : ℝ) (p : A) (s : Iic t) : ℝ≥0∞ := surv P s p

/-- The survival function after time t, given survival up to t. -/
def future (P : A → Measure EReal) (t : ℝ) (p : A) (u : Ioi t) : ℝ≥0∞ := surv P u p/surv P t p

/-- The random law P is neutral to the right under the prior π. -/
def Neutral (π : Measure A) (P : A → Measure EReal) : Prop := ∀ t : ℝ, IndepFun (past P t) (future P t) (π[|{p | surv P t p ≠ 0}])

/-- The σ-algebra of the past. -/
abbrev pastSpace (P : A → Measure EReal) (t : ℝ) : MeasurableSpace A := MeasurableSpace.comap (past P t) MeasurableSpace.pi

/-- The σ-algebra of the future. -/
abbrev futureSpace (P : A → Measure EReal) (t : ℝ) : MeasurableSpace A := MeasurableSpace.comap (future P t) MeasurableSpace.pi

variable {P : A → Measure EReal} (hP : Measurable P)

include hP in
theorem measurable_surv (t : ℝ) : Measurable (surv P t) := (Measure.measurable_coe measurableSet_Ioi).comp hP

include hP in
theorem measurableSet_alive (t : ℝ) : MeasurableSet {p | surv P t p ≠ 0} := (measurable_surv hP t (measurableSet_singleton 0)).compl

include hP in
theorem pastSpace_le (t : ℝ) : pastSpace P t ≤ ‹MeasurableSpace A› := Measurable.comap_le (Measurable.of_eval fun s => measurable_surv hP s)

include hP in
theorem futureSpace_le (t : ℝ) : futureSpace P t ≤ ‹MeasurableSpace A› := Measurable.comap_le (Measurable.of_eval fun u => (measurable_surv hP u).div (measurable_surv hP t))

omit [MeasurableSpace A] in
theorem past_measurable {t s : ℝ} (h : s ≤ t) : Measurable[pastSpace P t] (surv P s) :=
  (measurable_pi_apply (⟨s,h⟩ : Iic t)).comp (comap_measurable (past P t))

omit [MeasurableSpace A] in
theorem future_measurable {t u : ℝ} (h : t < u) : Measurable[futureSpace P t] fun p => surv P u p/surv P t p :=
  (measurable_pi_apply (⟨u,h⟩ : Ioi t)).comp (comap_measurable (future P t))

include hP in
/-- Independence given survival up to t, without a conditional law. -/
theorem split_iff {π : Measure A} [IsFiniteMeasure π] (t : ℝ) : IndepFun (past P t) (future P t) (π[|{p | surv P t p ≠ 0}]) ↔ Split (pastSpace P t) (futureSpace P t) π {p | surv P t p ≠ 0} := by
  have hE := measurableSet_alive hP t
  rw [IndepFun_iff_Indep]
  constructor
  · intro h G H hG hH
    by_cases h₀ : π {p | surv P t p ≠ 0} = 0
    · rw [h₀,mul_zero,measure_mono_null inter_subset_left h₀,zero_mul]
    have h₁ := (Indep_iff _ _ _).mp h G H hG hH
    rw [cond_apply hE,cond_apply hE,cond_apply hE] at h₁
    exact unnormalize_mul (ENNReal.inv_mul_cancel h₀ (measure_ne_top π _)) h₁
  · intro h
    refine (Indep_iff _ _ _).mpr fun G H hG hH => ?_
    rw [cond_apply hE,cond_apply hE,cond_apply hE]
    by_cases h₀ : π {p | surv P t p ≠ 0} = 0
    · rw [measure_mono_null inter_subset_left h₀,measure_mono_null inter_subset_left h₀,mul_zero,zero_mul]
    exact normalize_mul (ENNReal.inv_mul_cancel h₀ (measure_ne_top π _)) (h G H hG hH)

omit [MeasurableSpace A] in
/-- A random probability law on the extended line is measurable if its survival function is. -/
theorem measurable_of_survival {m : MeasurableSpace A} {κ : A → Measure EReal} [∀ p, IsProbabilityMeasure (κ p)] (h : ∀ a : ℝ, Measurable[m] fun p => κ p (Ioi (a : EReal))) : Measurable[m] κ := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := range Ioi) ?_ isPiSystem_Ioi ?_
  · exact (BorelSpace.measurable_eq (α := EReal)).trans (borel_eq_generateFrom_Ioi EReal)
  · rintro _ ⟨a,rfl⟩
    induction a with
    | bot =>
      have h₁ : Ioi (⊥ : EReal) = ⋃ k : ℕ, Ioi (((-(k : ℝ) : ℝ)) : EReal) := by
        ext x
        simp only [mem_Ioi,mem_iUnion]
        constructor
        · intro hx
          induction x with
          | bot => exact (lt_irrefl _ hx).elim
          | top => exact ⟨0,EReal.coe_lt_top _⟩
          | coe x =>
            obtain ⟨k,hk⟩ := exists_nat_gt (-x)
            exact ⟨k,EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        · rintro ⟨k,hk⟩
          exact lt_of_le_of_lt bot_le hk
      have h₂ : Monotone fun k : ℕ => Ioi (((-(k : ℝ) : ℝ)) : EReal) := fun i j hij => Ioi_subset_Ioi (EReal.coe_le_coe_iff.mpr (neg_le_neg (Nat.cast_le.mpr hij)))
      have h₃ (p : A) : κ p (Ioi ⊥) = ⨆ k : ℕ, κ p (Ioi (((-(k : ℝ) : ℝ)) : EReal)) := by rw [h₁,h₂.measure_iUnion]
      simp only [h₃]
      exact Measurable.iSup fun k => h _
    | top =>
      simp only [Ioi_top,measure_empty]
      exact measurable_const
    | coe a => exact h a

/-- Times after t are replaced by infinity. -/
def cap (t : ℝ) (x : EReal) : EReal := if x ≤ t then x else ⊤

theorem measurable_cap (t : ℝ) : Measurable (cap t) := Measurable.ite measurableSet_Iic measurable_id measurable_const

variable [∀ p, IsProbabilityMeasure (P p)]

instance (t : ℝ) (p : A) : IsProbabilityMeasure ((P p).map (cap t)) := (Measure.isProbabilityMeasure_map_iff (measurable_cap t).aemeasurable).mpr inferInstance

omit [MeasurableSpace A] in
/-- The law of the capped time depends on the past only. -/
theorem measurable_capped (t : ℝ) : Measurable[pastSpace P t] fun p => (P p).map (cap t) := by
  refine measurable_of_survival fun a => ?_
  have h₁ (p : A) : (P p).map (cap t) (Ioi (a : EReal)) = surv P (min a t) p := by
    rw [Measure.map_apply (measurable_cap t) measurableSet_Ioi,surv]
    congr 1
    ext x
    change (a : EReal) < cap t x ↔ ((min a t : ℝ) : EReal) < x
    unfold cap
    split_ifs with h
    · constructor
      · exact fun h' => lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (min_le_left _ _)) h'
      · intro h'
        rcases le_total a t with h₂ | h₂
        · rwa [min_eq_left h₂] at h'
        · rw [min_eq_right h₂] at h'
          exact (not_lt.mpr h h').elim
    · exact ⟨fun _ => lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (min_le_right _ _)) (not_le.mp h),fun _ => EReal.coe_lt_top a⟩
  simp only [h₁]
  exact past_measurable (min_le_right _ _)

open Classical in
/-- The law of the time, given survival up to t. If this event has probability zero, then the value is a point mass at t. -/
def residual (P : A → Measure EReal) (t : ℝ) (p : A) : Measure EReal := if surv P t p = 0 then Measure.dirac (t : EReal) else (surv P t p)⁻¹ • (P p).restrict (Ioi (t : EReal))

instance (t : ℝ) (p : A) : IsProbabilityMeasure (residual P t p) := by
  unfold residual
  split_ifs with h
  · infer_instance
  · refine ⟨?_⟩
    rw [smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top (P p) _)

omit [MeasurableSpace A] [∀ p, IsProbabilityMeasure (P p)] in
theorem measure_residual_Ioi_eq_surv {t a : ℝ} (h : t < a) (p : A) :
    residual P t p (Ioi (a : EReal)) = surv P a p/surv P t p := by
  have h₁ : Ioi (a : EReal) ⊆ Ioi (t : EReal) := Ioi_subset_Ioi (EReal.coe_le_coe_iff.mpr h.le)
  unfold residual
  split_ifs with h₀
  · have h₂ : surv P a p = 0 := measure_mono_null h₁ h₀
    rw [h₂,ENNReal.zero_div,Measure.dirac_apply' _ measurableSet_Ioi]
    exact indicator_of_notMem (not_lt.mpr (EReal.coe_le_coe_iff.mpr h.le)) _
  · rw [smul_apply,Measure.restrict_apply measurableSet_Ioi,inter_eq_left.mpr h₁,smul_eq_mul,ENNReal.div_eq_inv_mul]
    rfl

omit [MeasurableSpace A] in
/-- The law of the time given survival depends on the future only. -/
theorem measurable_residual (t : ℝ) : Measurable[futureSpace P t] (residual P t) := by
  refine measurable_of_survival fun a => ?_
  rcases lt_trichotomy t a with h | h | h
  · simp only [measure_residual_Ioi_eq_surv h]
    exact future_measurable h
  · subst h
    have h₁ : Ioi (t : EReal) = ⋃ k : ℕ, Ioi (((t+1/((k : ℝ)+1) : ℝ)) : EReal) := by
      ext x
      simp only [mem_Ioi,mem_iUnion]
      constructor
      · intro hx
        induction x with
        | bot => exact (not_lt_bot hx).elim
        | top => exact ⟨0,EReal.coe_lt_top _⟩
        | coe x =>
          obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hx))
          exact ⟨k,EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      · rintro ⟨k,hk⟩
        exact lt_trans (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right t (by positivity))) hk
    have h₂ : Monotone fun k : ℕ => Ioi (((t+1/((k : ℝ)+1) : ℝ)) : EReal) := fun i j hij => by
      have h₃ : 1/((j : ℝ)+1) ≤ 1/((i : ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by have := Nat.cast_le (α := ℝ).mpr hij; linarith)
      exact Ioi_subset_Ioi (EReal.coe_le_coe_iff.mpr (by linarith))
    have h₃ (p : A) : residual P t p (Ioi (t : EReal)) = ⨆ k : ℕ, surv P (t+1/((k : ℝ)+1)) p/surv P t p := by
      rw [h₁,h₂.measure_iUnion]
      exact iSup_congr fun k => measure_residual_Ioi_eq_surv (lt_add_of_pos_right t (by positivity))
          p
    simp only [h₃]
    exact Measurable.iSup fun k => future_measurable (lt_add_of_pos_right t (by positivity))
  · have h₁ (p : A) : residual P t p (Ioi (a : EReal)) = 1 := by
      refine (prob_compl_eq_zero_iff measurableSet_Ioi).mp ?_
      unfold residual
      split_ifs with h₀
      · rw [Measure.dirac_apply' _ measurableSet_Ioi.compl]
        exact indicator_of_notMem (s := (Ioi (a : EReal))ᶜ) (not_not_intro (EReal.coe_lt_coe_iff.mpr h)) _
      · have h₂ : (Ioi (a : EReal))ᶜ ∩ Ioi (t : EReal) = ∅ := by
          ext x
          simp only [mem_inter_iff,mem_compl_iff,mem_Ioi,mem_empty_iff_false,iff_false,not_and,not_lt]
          exact fun hx => hx.trans (EReal.coe_le_coe_iff.mpr h.le)
        rw [smul_apply,Measure.restrict_apply measurableSet_Ioi.compl,h₂,measure_empty,smul_zero]
    simp only [h₁]
    exact measurable_const

end NonparametricBayes.NeutralRight
