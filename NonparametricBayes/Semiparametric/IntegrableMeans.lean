/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.EnvelopeLaw
public import NonparametricBayes.Contraction.Coupling
public import NonparametricBayes.Consistency.OuterLimit

/-! # Means and maxima of integrable functions in outer probability
The weak law of large numbers for an integrable function, and the maximum of a square integrable function over a sample, along growing samples. Yiu, Fong, Holmes, and Rousseau, JRSS-B 87 (2025), Theorem 1, pp. 1032–1033.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.OneStep

open BridgeLimit
variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {f : X → ℝ}

/-- The weak law of large numbers for an integrable function. -/
theorem mean_tendsto (hf : Measurable f) (hi : Integrable f P) :
    Tendsto (fun p : Σ n : ℕ, Fin n → X => empirical f p.2) (outerLimit atTop fun n => Measure.pi fun _ : Fin n => P) (𝓝 (∫ x, f x ∂P)) := by
  let μ := Measure.infinitePi fun _ : ℕ => P
  have hm (n : ℕ) : Measurable fun x : Fin n → X => empirical f x := by unfold empirical; fun_prop
  have hr (n : ℕ) :
      MeasurePreserving (fun ω : ℕ → X => fun i : Fin n => ω i) μ (Measure.pi fun _ : Fin n => P) :=
        measurePreserving_prefix P n
  have h₁ :=
      ae_tendsto_empirical (μ := μ) (Z := fun i ω => ω i) (P := P)
        (fun i => measurePreserving_eval_infinitePi _ i)
    (iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ x => x) fun _ => measurable_id) hf hi
  have h₂ := tendstoInMeasure_of_tendsto_ae (fun n => ((hm n).comp (hr n).measurable).aestronglyMeasurable) h₁
  rw [tendstoInMeasure_iff_dist] at h₂
  refine tendsto_outerLimit_iff.mpr fun U hU => ?_
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h₂ ε hε) (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
  have hs : MeasurableSet {x : Fin n → X | ε ≤ dist (empirical f x) (∫ x, f x ∂P)} := measurableSet_le measurable_const ((hm n).dist measurable_const)
  refine (measure_mono fun x hx => ?_).trans ((hr n).measure_preimage hs.nullMeasurableSet).ge
  exact not_lt.mp fun h => hx (hU (Metric.mem_ball.mpr h))

/-- The maximum of a square integrable function over a sample is of smaller order than the root of the sample size. -/
theorem eventually_max_le (hf : Measurable f) (h₂ : MemLp f 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Σ n : ℕ, Fin n → X in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => P), ∀ i, |f (p.2 i)| ≤ ε*√p.1 := by
  have hi : Integrable (fun x => f x^2) P := h₂.integrable_sq
  let A := fun n : ℕ => {x | ε*√n < |f x|}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const (measurable_norm.comp hf)
  have h₃ : Tendsto (fun n => ∫ x, (A n).indicator (fun x => f x^2/ε^2) x ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n => (A n).indicator (fun x => f x^2/ε^2)) (f := fun _ => 0) (fun x => f x^2/ε^2)
      (fun n => (((hf.pow_const 2).div_const _).indicator (hA n)).aestronglyMeasurable) (hi.div_const _)
      (fun n => ae_of_all _ fun x => (norm_indicator_le_norm_self _ x).trans_eq (Real.norm_of_nonneg (by positivity)))
      (ae_of_all _ fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(Tendsto.const_mul_atTop hε (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop |f x|] with n hn
        have h : x ∉ A n := fun h => not_lt.mpr hn h
        exact (indicator_of_notMem h (fun x => f x^2/ε^2)).symm)
    simpa using h
  have h₄ := ENNReal.tendsto_ofReal h₃
  rw [ENNReal.ofReal_zero] at h₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₄ (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
  have h₅ : {x : Fin n → X | ¬ ∀ i, |f (x i)| ≤ ε*√n} ⊆ ⋃ i, (fun x : Fin n → X => x i) ⁻¹' A n := fun x hx => by
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact mem_iUnion.mpr ⟨i,not_le.mp hi⟩
  refine (measure_mono h₅).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  simp only [fun i : Fin n => (measurePreserving_eval (fun _ : Fin n => P) i).measure_preimage (hA n).nullMeasurableSet]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ofReal_measureReal,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_indicator (hA n)]
  have h₆ : ∫ x in A n, (n:ℝ) ∂P ≤ ∫ x in A n, f x^2/ε^2 ∂P := by
    refine setIntegral_mono_on (integrable_const _).integrableOn (hi.div_const _).integrableOn (hA n) fun x hx => ?_
    rw [le_div_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ (by positivity) (show ε*√n ≤ |f x| from (show ε*√n < |f x| from hx).le) 2
    rw [sq_abs,mul_pow,sq_sqrt (Nat.cast_nonneg n)] at h
    linarith
  rw [setIntegral_const,smul_eq_mul] at h₆
  linarith

end NonparametricBayes.OneStep
