/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.IndependentPerturbation
public import NonparametricBayes.DirichletLimit.BootstrapLaplace
public import NonparametricBayes.DirichletLimit.PriorBudget

/-! # Transfer the bootstrap transform to the specified posterior
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Full posterior at every data vector, including ties.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit
variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] [IsProbabilityMeasure Q]
    {G f : X → ℝ} {C c M T u δ t : ℝ} {n : ℕ} {x : Fin n → X}

theorem ae_abs_tilt_le_priorFactor (h : IsDirichletProcess α D) (i : Fin n)
    (hm : Measurable G) (hi : Integrable G α) (hp : ∀ z, 0 ≤ G z)
    (hf : Measurable f) (hg : ∀ z, |f z| ≤ G z) (hM : ∀ j, G (x j) ≤ M) (ht : |t| ≤ T) :
    ∀ᵐ z ∂(D.prod (bayesianBootstrap x i)).prod (betaMeasure (α.real univ) n),
      |tilt x f t (convexDraw z) - tilt x f t z.1.2| ≤
        priorFactor G n T M (z.1.1,z.2)*tilt x f t z.1.2 := by
  have ha : 0 < α.real univ := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  have hn := Nat.zero_lt_of_lt i.isLt
  have := isProbabilityMeasureBeta ha (by positivity : 0 < (n:ℝ))
  have h₁ :=
      ae_perturb_nonneg_and_abs_atMeasure_le_perturb h
        (MeasurePreserving.id (bayesianBootstrap x i)) hm hi hp
  have h₂ := ae_abs_atMeasure_le x i hm (M := M)
    (fun j => by rw [abs_of_nonneg (hp _)]; exact hM j)
  have h₃ : ∀ᵐ z ∂D.prod (bayesianBootstrap x i), |atMeasure G z.2| ≤ M :=
    Measure.quasiMeasurePreserving_snd.ae h₂
  filter_upwards [h₁,Measure.quasiMeasurePreserving_fst.ae h₃,
    Measure.quasiMeasurePreserving_snd.ae (betaMeasure_support (α.real univ) n)] with z hz hb hv
  have hT := (abs_nonneg t).trans ht
  have hy := atMeasure_nonneg hp z.1.1
  refine abs_le_multiplier (mul_nonneg (show 0 ≤ T*√n by positivity) hv.1)
    ((hp _).trans (hM i)) hy ?_
  rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  have he : |atMeasure f (convexDraw z)-atMeasure f z.1.2| ≤
      (atMeasure G z.1.1 + M)*z.2 :=
    (hz.2 f hf hg).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl ((le_abs_self _).trans hb)) hv.1)
  exact (mul_le_mul (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _)) he
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem integrable_tilt_and_abs_transform_le_priorCost (h : IsDirichletProcess α D) (i : Fin n)
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    (he : EnvelopeTail α G C c) (hm : Measurable G) (hp : ∀ z, 0 ≤ G z)
    (hf : Measurable f) (hg : ∀ z, |f z| ≤ G z) (hM : ∀ j, G (x j) ≤ M) (ht : |t| ≤ T)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hu : 0 ≤ u) (hδ : 0 < δ) (hv : u+δ < 1)
    (hd : c*T^2 + T*((2*c+M)/√n) ≤ u) :
    Integrable (tilt x f t) Q ∧
    |transform Q x f t - transform (bayesianBootstrap x i) x f t| ≤
      priorCost (α.real univ) C c M T u δ n * transform (bayesianBootstrap x i) x f t := by
  have ha : 0 < α.real univ := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  have hn := Nat.zero_lt_of_lt i.isLt
  have := isProbabilityMeasureBeta ha (by positivity : 0 < (n:ℝ))
  have hT := (abs_nonneg t).trans ht
  have hM₀ := (hp _).trans (hM i)
  obtain ⟨hk,hk'⟩ := betaFactor_mean ha hn hT hM₀ hC hu hδ hv c
  have hj := bootstrap_integrable x i hf (fun j => (hg _).trans (hM j)) t
  have hs := measurable_tilt x hf t
  obtain ⟨h₁,h₂⟩ := integrable_prod_and_abs_le (hs.comp measurable_convexDraw) hj
    (fun p => (exp_pos _).le) hk (priorFactor_mean h he hm hp hn hT hM₀ hC hc hδ hd)
    (ae_abs_tilt_le_priorFactor h i hm (he.integrable hm hp) hp hf hg hM ht)
    (measurable_priorFactor hm n T M) hs
  have heq := h.weightedUpdate_eq_bootstrap_mixture x i hq
  rw [Fintype.card_fin,betaProcessMixture] at heq
  rw [heq,integrable_map_measure hs.aestronglyMeasurable measurable_convexDraw.aemeasurable,
    transform,integral_map measurable_convexDraw.aemeasurable hs.aestronglyMeasurable]
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right hk' (integral_nonneg fun _ => (exp_pos _).le))⟩

end NonparametricBayes.LaplaceTransform
