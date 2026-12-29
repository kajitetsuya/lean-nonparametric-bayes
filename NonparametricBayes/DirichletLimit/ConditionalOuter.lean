/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.JointTable

/-! # Conditional outer almost sure Dirichlet Bernstein–von Mises
GV (2017), Theorem 12.2, pp. 364–365. Simultaneous outer tail control
and vanishing cover gaps on the joint data and simulation spaces.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction
namespace NonparametricBayes.DirichletDonsker
open BridgeLimit OuterTest

variable {X : Type*} [MeasurableSpace X] {P α : Measure X}
    [IsProbabilityMeasure P] [IsFiniteMeasure α]
    {F : Set (X → ℝ)} {G : X → ℝ} {D : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure D]

theorem exists_joint_posterior (hd : IsDonsker P F) (hf : ∀ f ∈ F, Measurable f)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (ho : outerLIntegral (P+α) (fun z => ENNReal.ofReal (G z^2)) < ⊤)
    (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → X) (ProbabilityMeasure X)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, 0 < n → ∀ x, IsDirichletProcess (α+∑ j, Measure.dirac (x j)) (R n x)) :
    ∃ W : Measure (LInf F), IsProbabilityMeasure W ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (φ : Fin k → F), W.map (coordVec φ) = multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : X → ℝ))) ∧
      JointAS (canonLaw P) α D (row canonSample)
        (fun n ω => R n (row canonSample n ω)) (evals F) (expected W) := by
  rw [outerLIntegral_eq_lintegral_measurableCover] at ho
  obtain ⟨H,hH,hu,B,hm,hb,hB,A,ha,h₀,he⟩ := exists_outer_envelope (G := G)
    (measurable_measurableCover _ _) ho (le_measurableCover _ _)
  have hp : P ≤ P+α := fun _ => by rw [add_apply];exact le_self_add
  have hα : α ≤ P+α := fun _ => by rw [add_apply];exact le_add_self
  have hF : ∀ f ∈ F, ∀ z, |f z| ≤ H z :=
    fun f h z => (hg f h z).trans ((le_abs_self _).trans (hu z))
  have h₂ := hH.mono_measure hp
  have hl : ∀ f ∈ F, MemLp f 2 P := fun f h =>
    h₂.mono' (hf f h).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact hF f h x)
  have h' := hd.isDonskerL2 hf hl
    (fun _ h => abs_integral_le_integral_of_envelope (h₂.integrable one_le_two) hF h)
  obtain ⟨W,hW,hK,_,hc,ht⟩ := exists_bootstrap_arbitrary hd hf h₂ hF
  refine ⟨W,hW,hK,hc,fun ε hε => ?_⟩
  obtain ⟨r,hr,hr₀,hr'⟩ := exists_tariff hf h' h₂ hF ht (ε/2) (half_pos hε)
  let x := fun n (ω : ℕ → X) => row canonSample n ω
  have hme (i : ℕ) : MeasurePreserving (canonSample i) (canonLaw P) P :=
    ⟨measurable_canonSample i,map_canonSample P i⟩
  have hi := hB.integrable one_le_two
  have hs := ae_tendsto_empirical hme (iIndepFun_canonSample P) hm (hi.mono_measure hp)
  have ha' : ∀ᵐ z ∂P, z ∈ A := ae_iff.mpr (le_bot_iff.mp ((hp _).trans h₀.le))
  have hh := ae_all_iff.mpr fun i => (hme i).quasiMeasurePreserving.ae ha'
  let cost := fun n ω => ENNReal.ofReal (penalty α D B (x n ω))
  have hx (n) : Measurable (x n) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hm' (n) : Measurable (cost n) := by
    have he := hx n
    unfold cost penalty charge allowance empirical
    fun_prop
  refine ⟨fun n ω => r n ω + cost n ω,fun n => (hr n).add (hm' n),?_,?_⟩
  · filter_upwards [hr₀,hs] with ω h₁ h₂
    have ht' := tendsto_penalty (α := α) (D := D) (x := fun n => x n ω) h₂
    filter_upwards [h₁,ht'.eventually (ge_mem_nhds (half_pos hε))] with n hn he'
    refine (add_le_add hn (ENNReal.ofReal_le_ofReal he')).trans_eq ?_
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]
  intro n i a
  exact jointBound_posteriorSpace h ha (le_bot_iff.mp ((hα _).trans h₀.le)) hm (hi.mono_measure hα)
      hb
    (fun j : F => hf _ j.2) (fun z hz j => (hF j j.2 z).trans_eq (he z hz)) (hx n)
    (hh.mono fun _ h' i => h' i) (M := fun ω => R n (x n ω))
    (fun ω => hR _ (Nat.zero_lt_of_lt i.isLt) _) i a (hr' n i)

theorem bernstein_von_mises_outerAS (hd : IsDonsker P F) (hf : ∀ f ∈ F, Measurable f)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (ho : outerLIntegral (P+α) (fun z => ENNReal.ofReal (G z^2)) < ⊤)
    (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → X) (ProbabilityMeasure X)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, 0 < n → ∀ x, IsDirichletProcess (α+∑ j, Measure.dirac (x j)) (R n x)) :
    ∃ W : Measure (LInf F), IsProbabilityMeasure W ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (φ : Fin k → F), W.map (coordVec φ) = multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : X → ℝ))) ∧
      OuterBrackets (canonLaw P) α D (row canonSample)
        (fun n ω => R n (row canonSample n ω)) (evals F) (expected W) ∧
      ∀ φ, LipschitzTest (I := F) φ → ∀ i : ∀ n : ℕ, Fin (n+1), ∀ a : ℕ → Bool,
        ∀ᵐ ω ∂canonLaw P, Tendsto (fun n =>
          condCoverGap (canonLaw P) (posteriorSpace D (α.real univ) (n+1))
            (fun z => φ (BridgeLimit.posterior (row canonSample (n+1) z.1) (i n)
              (evals F) (R (n+1) (row canonSample (n+1) z.1)) (a n) z.2)) ω) atTop (𝓝 0) := by
  obtain ⟨W,hW,hK,hc,hj⟩ := exists_joint_posterior hd hf hg ho h R hR
  exact ⟨W,hW,hK,hc,hj.outerBrackets_outer h,
      fun _ hφ i a => ae_tendsto_condCoverGap_posteriorSpace h hj hφ i a⟩

end NonparametricBayes.DirichletDonsker
