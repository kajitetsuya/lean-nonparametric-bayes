/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BootstrapNormal
public import NonparametricBayes.Semiparametric.BootstrapSpread
public import NonparametricBayes.Semiparametric.CloseVariables
public import NonparametricBayes.DirichletLimit.EnvelopeMean

/-! # The one-step posterior along a filter of samples
A draw from the one-step posterior is the functional at a draw from an initial posterior, plus the mean of the influence function at that draw under an independent draw from the Bayesian bootstrap. The law is asymptotically normal under five conditions. The initial posterior concentrates on sets of parameters. On these sets, the one-step estimates are uniformly close to the center, and the influence functions are uniformly close to a fixed function in mean square over the sample. The maximum of the fixed function over the sample is of smaller order than the root of the sample size, and its sample variances converge. The initial posterior can be any probability measure. The functional is from Yiu, Fong, Holmes, and Rousseau, JRSS-B 87 (2025), Definition 2, pp. 1030–1031. The result is used here in the proof of their Theorem 1.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.OneStep

open LaplaceTransform BridgeLimit FractionalPosterior
variable {Z : Type*} [MeasurableSpace Z]

/-- The corrected functional of Definition 2. The first argument is a draw from the initial posterior, and the second is a draw from the Bayesian bootstrap. -/
def corrected {Θ : Type*} (χ : Θ → ℝ) (ψ : Θ → Z → ℝ) (p : Θ × ProbabilityMeasure Z) : ℝ := χ p.1+atMeasure (ψ p.1) p.2

theorem measurable_corrected {Θ : Type*} [MeasurableSpace Θ] {χ : Θ → ℝ} (hχ : Measurable χ) {ψ : Θ → Z → ℝ} (hψ : Measurable (Function.uncurry ψ)) :
    Measurable (corrected χ ψ) := by
  have h : Measurable (Function.uncurry fun (p : Θ × ProbabilityMeasure Z) z => ψ p.1 z) :=
    hψ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (hχ.comp measurable_fst).add
    (h.stronglyMeasurable.integral_kernel_prod_right (κ := (sampleOnce Z).comap Prod.snd measurable_snd)).measurable

/-- For one influence function, the scaled errors of its mean and of the mean of the limit function under the Bayesian bootstrap are close. -/
theorem difference_tail_le {n : ℕ} (hn : 0 < n) {x : Fin n → Z} {Q : Measure (ProbabilityMeasure Z)}
    [IsProbabilityMeasure Q]
    (hQ : IsDirichletProcess (∑ j, Measure.dirac (x j)) Q) {f g : Z → ℝ} (hf : Measurable f) (hg : Measurable g) {ε : ℝ} (hε : 0 < ε) :
    Q {q | ε ≤ |√n*(atMeasure f q-empirical f x)-√n*(atMeasure g q-empirical g x)|} ≤ ENNReal.ofReal (empirical (fun z => (f z-g z)^2) x/ε^2) := by
  have he : Q = bayesianBootstrap x ⟨0,hn⟩ := hQ.unique (isDirichletProcess_bootstrap _ _)
  have h₁ := draw_integrable hQ (counts_integrable x hf)
  have h₂ := draw_integrable hQ (counts_integrable x hg)
  have h := measure_bayesianBootstrap_le x ⟨0,hn⟩ (hf.sub hg) hε
  rw [← he] at h
  refine (measure_mono_ae ?_).trans h
  filter_upwards [h₁,h₂] with q h₁ h₂ hq
  have e₁ : atMeasure (f-g) q = atMeasure f q-atMeasure g q := integral_sub h₁ h₂
  have e₂ : empirical (f-g) x = empirical f x-empirical g x := by
    simp only [empirical,Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]
  change ε ≤ |√n*(atMeasure (f-g) q-empirical (f-g) x)|
  rw [e₁,e₂]
  refine (show ε ≤ _ from hq).trans_eq (congrArg _ ?_)
  ring

variable {I : Type*} {l : Filter I} {Θ : I → Type*} [∀ i, MeasurableSpace (Θ i)] {N : I → ℕ} {x : ∀ i, Fin (N i) → Z}
  {G : ∀ i, Measure (Θ i)} [∀ i, IsProbabilityMeasure (G i)] {Q : I → Measure (ProbabilityMeasure Z)} [∀ i, IsProbabilityMeasure (Q i)]
  {χ : ∀ i, Θ i → ℝ} {ψ : ∀ i, Θ i → Z → ℝ} {ψ₀ : Z → ℝ} {H : ∀ i, Set (Θ i)} {c : I → ℝ}

/-- The one-step posterior is asymptotically normal along a filter of samples. -/
theorem tendsto_one_step_filter (hN : Tendsto N l atTop)
    (hQ : ∀ᶠ i in l, IsDirichletProcess (∑ j, Measure.dirac (x i j)) (Q i))
    (hχ : ∀ i, Measurable (χ i)) (hψ : ∀ i, Measurable (Function.uncurry (ψ i))) (hψ₀ : Measurable ψ₀) (hH : ∀ i, MeasurableSet (H i))
    (hmass : Tendsto (fun i => G i (H i)) l (𝓝 1))
    (hbias : ∀ ε, 0 < ε → ∀ᶠ i in l, ∀ θ ∈ H i, |√(N i)*(χ i θ+empirical (ψ i θ) (x i)-c i)| ≤ ε)
    (hclose : ∀ ε, 0 < ε → ∀ᶠ i in l, ∀ θ ∈ H i, empirical (fun z => (ψ i θ z-ψ₀ z)^2) (x i) ≤ ε)
    (hmax : ∀ ε, 0 < ε → ∀ᶠ i in l, ∀ j, |ψ₀ (x i j)| ≤ ε*√(N i)) {v : ℝ≥0} (hv : Tendsto (fun i => varianceRow (x i) ψ₀) l (𝓝 v)) :
    Tendsto (fun i => law ((G i).prod (Q i)) (((measurable_corrected (hχ i) (hψ i)).sub_const (c i)).const_mul √(N i))) l (𝓝 (centered v)) := by
  have hm₀ (i : I) : Measurable fun q => √(N i)*(atMeasure ψ₀ q-empirical ψ₀ (x i)) := ((measurable_atMeasure hψ₀).sub_const _).const_mul _
  have hx : Tendsto (fun i => law ((G i).prod (Q i)) ((hm₀ i).comp measurable_snd)) l (𝓝 (centered v)) := by
    refine (tendsto_bootstrap_normal hN hQ hψ₀ hmax hv).congr fun i => Subtype.ext ?_
    change (Q i).map _ = ((G i).prod (Q i)).map _
    rw [← Measure.map_map (hm₀ i) measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
  refine tendsto_law_of_close _ _ (fun ε hε => ?_) hx
  have hc : Tendsto (fun i => G i (H i)ᶜ) l (𝓝 0) := by
    have h := ENNReal.Tendsto.sub tendsto_const_nhds hmass (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h
    exact h.congr fun i => (prob_compl_eq_one_sub (hH i)).symm
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  have k₁ : Tendsto (fun κ : ℝ => ENNReal.ofReal (κ/(ε/2)^2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun κ : ℝ => ENNReal.ofReal (κ/(ε/2)^2)) (𝓝 0) (𝓝 (ENNReal.ofReal (0/(ε/2)^2))) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    rw [zero_div,ENNReal.ofReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨κ,k₂,hκ⟩ := ((k₁.eventually_le_const (ENNReal.half_pos hδ.ne')).and self_mem_nhdsWithin).exists
  filter_upwards [hQ,hN.eventually_gt_atTop 0,hbias (ε/2) (half_pos hε),hclose κ hκ,hc.eventually_le_const (ENNReal.half_pos hδ.ne')] with i h₁ hn h₂ h₃ h₄
  let Y := fun p : Θ i × ProbabilityMeasure Z => √(N i)*(corrected (χ i) (ψ i) p-c i)
  let X := fun p : Θ i × ProbabilityMeasure Z => √(N i)*(atMeasure ψ₀ p.2-empirical ψ₀ (x i))
  have hY : Measurable Y := ((measurable_corrected (hχ i) (hψ i)).sub_const (c i)).const_mul √(N i)
  have hX : Measurable X := (hm₀ i).comp measurable_snd
  have hS : MeasurableSet {p | ε ≤ |Y p-X p|} := measurableSet_le measurable_const (measurable_norm.comp (hY.sub hX))
  change ((G i).prod (Q i)) {p | ε ≤ |Y p-X p|} ≤ δ
  rw [Measure.prod_apply hS]
  have h₅ (θ : Θ i) : Q i (Prod.mk θ ⁻¹' {p | ε ≤ |Y p-X p|}) ≤ δ/2+(H i)ᶜ.indicator 1 θ := by
    by_cases hθ : θ ∈ H i
    · refine le_trans
        ((measure_mono fun q hq => ?_).trans
          ((difference_tail_le hn h₁ ((hψ i).comp measurable_prodMk_left) hψ₀ (half_pos hε)).trans
        ((ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h₃ θ hθ) (sq_nonneg _))).trans k₂))) le_self_add
      have h₆ : ε ≤ |Y (θ,q)-X (θ,q)| := hq
      have e : Y (θ,q)-X (θ,q) = √(N i)*(χ i θ+empirical (ψ i θ) (x i)-c i)+
          (√(N i)*(atMeasure (ψ i θ) q-empirical (ψ i θ) (x i))-√(N i)*(atMeasure ψ₀ q-empirical ψ₀ (x i))) := by
        simp only [Y,X,corrected]
        ring
      rw [e] at h₆
      have h₇ := h₂ θ hθ
      change ε/2 ≤ |√(N i)*(atMeasure (ψ i θ) q-empirical (ψ i θ) (x i))-√(N i)*(atMeasure ψ₀ q-empirical ψ₀ (x i))|
      linarith [abs_add_le (√(N i)*(χ i θ+empirical (ψ i θ) (x i)-c i))
        (√(N i)*(atMeasure (ψ i θ) q-empirical (ψ i θ) (x i))-√(N i)*(atMeasure ψ₀ q-empirical ψ₀ (x i)))]
    · rw [indicator_of_mem (show θ ∈ (H i)ᶜ from hθ)]
      exact prob_le_one.trans le_add_self
  refine (lintegral_mono h₅).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_indicator_one (hH i).compl]
  exact (add_le_add le_rfl h₄).trans_eq (ENNReal.add_halves δ)

end NonparametricBayes.OneStep
