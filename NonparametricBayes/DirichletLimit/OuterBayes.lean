/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterWild
import EmpiricalProcess.Statistics.BayesianBootstrap

/-! # Normalize standard exponential weights almost surely in the data
GV (2017), Theorem 12.2, pp. 364–365.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Real Set Filter
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.OuterTest

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {F : Set (X → ℝ)} {G : X → ℝ}
    {ν : Measure (LInf F)} [IsProbabilityMeasure ν]

theorem tendsto_dBL_bayesCondLaw (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    {R : Measure ℝ} [IsProbabilityMeasure R] (z : ℕ → X)
    (h : Tendsto (fun n => dBL (wildCondLaw hg R (fun i : Fin n => z i)) ν) atTop (𝓝 0))
    (h₂ : MemLp id 2 (R.map fun x => x / 1 - 1))
    (h₀ : ∫ x, x ∂(R.map fun y => y / 1 - 1) = 0) :
    Tendsto (fun n => dBL (bayesCondLaw hg R (fun i : Fin n => z i)) ν) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h₁ => .of_forall fun _ => h₁.trans_le (dBL_nonneg _ _),?_⟩
  intro ε hε
  have hlim : Tendsto (fun k : ℕ => ν {y | (k:ℝ) < ‖y‖}) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (μ := ν)
      (s := fun k : ℕ => {y : LInf F | (k:ℝ) < ‖y‖})
      (fun _ => (measurableSet_lt measurable_const continuous_norm.measurable).nullMeasurableSet)
      (fun i j hij y hy => lt_of_le_of_lt (show (i:ℝ) ≤ j by exact_mod_cast hij) hy) ⟨0,measure_ne_top _ _⟩
    have he : (⋂ k : ℕ, {y : LInf F | (k:ℝ) < ‖y‖}) = ∅ := by
      ext y
      simp only [mem_iInter,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_forall,not_lt]
      exact exists_nat_ge _
    rwa [he,measure_empty] at ht
  have he : 0 < ε/16 := by positivity
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
  have hv : ν.real {y | (k:ℝ) < ‖y‖} < ε/16 := ENNReal.toReal_lt_of_lt_ofReal hk
  let a := min (1/2) (ε/(16*((k:ℝ)+1)))
  have ha : 0 < a := by unfold a;positivity
  have hu : a*(k+1) ≤ ε/16 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 16*((k:ℝ)+1))).mp
      (show a ≤ ε/(16*((k:ℝ)+1)) from min_le_right _ _)
    linarith
  have hw := tendsto_measure_abs_mean_div_sub_one_gt R 1 h₂ h₀ ha
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds he),
    hw.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))] with n hn h₁ h₃
  have hl := dBL_bayesCondLaw_le hg R (m := 1) one_ne_zero hn
    (fun i : Fin n => z i) ν (Nat.cast_nonneg k) ha (min_le_left _ _)
  have hid : R.map (fun t => t / 1) = R := by simp
  rw [hid] at hl
  have hb := ENNReal.toReal_lt_of_lt_ofReal h₃
  unfold Measure.real at hl hv
  exact hl.trans_lt (by linarith)

theorem ae_tendsto_dBL_bayesCondLaw_expMeasure_one (hd : IsDonskerL2 P F)
    (hf : ∀ f ∈ F, Measurable f)
    (hm : AEMeasurable G P) (hG : MemLp G 2 P) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (hw : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInf P (hG.integrable one_le_two) hg
        (fun i : Fin n => canonSample i ω)) atTop ν) :
    ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => dBL (bayesCondLaw hg (expMeasure 1)
      (fun i : Fin n => ω i)) ν) atTop (𝓝 0) := by
  let R := expMeasure 1
  have : IsProbabilityMeasure R := isProbabilityMeasure_expMeasure one_pos
  let Y := fun t : ℝ => t/1-1
  have hy : Measurable Y := by unfold Y;fun_prop
  have hp : IsProbabilityMeasure (R.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have hL : lorentzNorm (R.map Y) 2 ≠ ⊤ :=
    lorentzNorm_map_div_sub_one_ne_top R one_ne_zero lorentzNorm_expMeasure_one_ne_top
  have hI : Integrable (fun y => y) R :=
    integrable_of_lorentzNorm_ne_top _ lorentzNorm_expMeasure_one_ne_top
  have h₀ : ∫ t, t ∂R.map Y = 0 := by
    rw [integral_map hy.aemeasurable continuous_id'.aestronglyMeasurable]
    unfold Y R
    rw [integral_sub (hI.div_const 1) (integrable_const _),integral_div,
      integral_id_expMeasure_one,integral_const,probReal_univ,one_smul]
    norm_num
  have h₁ : ∫ t, t^2 ∂R.map Y = 1 :=
    (integral_map hy.aemeasurable (continuous_pow 2).aestronglyMeasurable).trans
      integral_sub_one_sq_expMeasure_one
  filter_upwards [ae_tendsto_dBL_wildCondLaw hd hf hm hG hg hw h₀ h₁ hL] with ω hω
  refine tendsto_dBL_bayesCondLaw (R := R) hg ω ?_ (memLp_id_two_of_lorentzNorm_ne_top _ hL) h₀
  have he : Y = fun t => t-1 := by funext t;unfold Y;rw [div_one]
  simp only [he,wildCondLaw_map_sub] at hω
  exact hω

end NonparametricBayes.OuterTest
end
