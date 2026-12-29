/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterBayes
import NonparametricBayes.DirichletLimit.OuterProcess
import NonparametricBayes.DirichletLimit.RestrictedTransfer

/-! # Dirichlet posterior limits for arbitrary Donsker classes
GV (2017), Theorem 12.2, pp. 364–365. Use the outer square moment on
the sum of the two measures. A single full-measure set in the observation
space handles the bootstrap and the posterior mean simultaneously.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
namespace NonparametricBayes.DirichletDonsker
open BridgeLimit OuterTest

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {F : Set (X → ℝ)} {G : X → ℝ}

theorem exists_bootstrap_arbitrary (hd : IsDonsker P F) (hf : ∀ f ∈ F, Measurable f)
    (h₂ : MemLp G 2 P) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z) :
    ∃ W : Measure (LInf F), IsProbabilityMeasure W ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P (h₂.integrable one_le_two) hg (row canonSample n ω)) atTop W ∧
      (∀ k (φ : Fin k → F), W.map (coordVec φ) = multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : X → ℝ))) ∧
      ∀ᵐ ω ∂canonLaw P, Tendsto (fun n => dBL (bayesCondLaw hg (expMeasure 1)
        (row canonSample n ω)) W) atTop (𝓝 0) := by
  have hi := h₂.integrable one_le_two
  have hl : ∀ f ∈ F, MemLp f 2 P := fun f h =>
    h₂.mono' (hf f h).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact hg f h x)
  have h' := hd.isDonskerL2 hf hl (fun _ h => abs_integral_le_integral_of_envelope hi hg h)
  obtain ⟨hB,W,hprob,ht,hw⟩ := hd
  refine ⟨W,hprob,ht,hw,fun k φ => ?_,?_⟩
  · exact (hw.map (continuous_coordVec φ)).unique
      (weakConv_coordVec_empProcLInfOf hB hf hl φ)
  exact ae_tendsto_dBL_bayesCondLaw_expMeasure_one h' hf h₂.aestronglyMeasurable.aemeasurable h₂ hg
      hw

theorem exists_posterior_arbitrary {α : Measure X} [IsFiniteMeasure α]
    (hd : IsDonsker P F) (hf : ∀ f ∈ F, Measurable f)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (ho : outerLIntegral (P+α) (fun z => ENNReal.ofReal (G z^2)) < ⊤)
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → X) (ProbabilityMeasure X)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, 0 < n → ∀ x, IsDirichletProcess (α+∑ j, Measure.dirac (x j)) (R n x)) :
    ∃ W : Measure (LInf F), IsProbabilityMeasure W ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (φ : Fin k → F), W.map (coordVec φ) = multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : X → ℝ))) ∧
      ∀ᵐ ω ∂canonLaw P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        Brackets α D (row canonSample n ω) (fun f : F => (f : X → ℝ))
          (R n (row canonSample n ω)) (fun φ => ∫ z, φ (fun i => z i) ∂W) ε := by
  rw [outerLIntegral_eq_lintegral_measurableCover] at ho
  obtain ⟨H,hH,hu,B,hm,hb,hB,A,ha,h₀,he⟩ := exists_outer_envelope (G := G)
    (measurable_measurableCover _ _) ho (le_measurableCover _ _)
  have hp : P ≤ P+α := fun s => by rw [add_apply]; exact le_self_add
  have hα : α ≤ P+α := fun s => by rw [add_apply]; exact le_add_self
  have hF : ∀ f ∈ F, ∀ z, |f z| ≤ H z :=
    fun f h z => (hg f h z).trans ((le_abs_self _).trans (hu z))
  obtain ⟨W,hW,hK,_,hc,ht⟩ := exists_bootstrap_arbitrary hd hf (hH.mono_measure hp) hF
  refine ⟨W,hW,hK,hc,?_⟩
  have hme (i : ℕ) : MeasurePreserving (canonSample i) (canonLaw P) P :=
    ⟨measurable_canonSample i,map_canonSample P i⟩
  have hi := hB.integrable one_le_two
  have hs := ae_tendsto_empirical hme (iIndepFun_canonSample P) hm (hi.mono_measure hp)
  have ha' : ∀ᵐ z ∂P, z ∈ A := ae_iff.mpr (le_bot_iff.mp ((hp _).trans h₀.le))
  have hh := ae_all_iff.mpr fun i => (hme i).quasiMeasurePreserving.ae ha'
  filter_upwards [ht,hs,hh] with ω hω hx hgood
  let x := fun n => row canonSample n ω
  exact eventually_brackets_restricted_transfer h hm (hi.mono_measure hα) hb ha
    (le_bot_iff.mp ((hα _).trans h₀.le)) (fun j : F => hf _ j.2)
    (fun z hz j => (hF j j.2 z).trans_eq (he z hz)) (x := x) (fun _ i => hgood i)
    (Q := fun n => R n (x n)) ((eventually_gt_atTop 0).mono fun n hn => hR n hn _)
    (.of_forall fun n => controls_integral hf hF (x n)) hω hx

end NonparametricBayes.DirichletDonsker
