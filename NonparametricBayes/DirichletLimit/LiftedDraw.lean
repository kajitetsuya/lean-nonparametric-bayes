/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.EnvelopeMean

/-! # The actual posterior on a bootstrap realization space
GV (2017), Theorem 12.2. Any realization of the Bayesian bootstrap can be
used. Keep both terms of the prior perturbation, including the
negative bootstrap contribution.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {α : Measure X} [IsFiniteMeasure α] {D : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure D] {P : Measure U} [IsProbabilityMeasure P] {n : ℕ}
    {B : U → ProbabilityMeasure X} {Q : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure Q] {G : X → ℝ}

abbrev Input (X U : Type*) [MeasurableSpace X] := (ProbabilityMeasure X × U) × ℝ

/-- The simulation space of the posterior: a prior draw, a bootstrap seed, and an independent beta
weight. -/
def augment (D : Measure (ProbabilityMeasure X)) (P : Measure U) (a : ℝ) (n : ℕ) :=
  (D.prod P).prod (betaMeasure a n)

/-- The random probability measure obtained by mixing a prior draw and a bootstrap draw with the
simulated weight. -/
def lifted (B : U → ProbabilityMeasure X) (z : Input X U) :=
  convexDraw ((z.1.1,B z.1.2),z.2)

def perturb (G : X → ℝ) (B : U → ProbabilityMeasure X) (z : Input X U) :=
  (atMeasure G z.1.1 + atMeasure G (B z.1.2))*z.2

theorem isProbabilityMeasure_augment {a : ℝ} (ha : 0 < a) (hn : 0 < n) :
    IsProbabilityMeasure (augment D P a n) := by
  have := isProbabilityMeasureBeta ha (by positivity : 0 < (n:ℝ))
  unfold augment
  infer_instance

theorem measurePreserving_lifted_posterior (h : IsDirichletProcess α D)
    {x : Fin n → X} {i : Fin n} (hb : MeasurePreserving B P (bayesianBootstrap x i))
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q) :
    MeasurePreserving (lifted B) (augment D P (α.real univ) n) Q := by
  have ha : 0 < α.real univ := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have := isProbabilityMeasureBeta ha (by positivity : 0 < (n:ℝ))
  have ht := ((MeasurePreserving.id D).prod hb).prod
    (MeasurePreserving.id (betaMeasure (α.real univ) n))
  rw [h.weightedUpdate_eq_bootstrap_mixture x i hq,Fintype.card_fin]
  exact ⟨measurable_convexDraw.comp ht.measurable,
    (Measure.map_map measurable_convexDraw ht.measurable).symm.trans
      (congrArg (fun m => m.map convexDraw) ht.map_eq)⟩

omit [IsProbabilityMeasure P] in
theorem ae_perturb_nonneg_and_abs_atMeasure_le_perturb (h : IsDirichletProcess α D)
    {x : Fin n → X} {i : Fin n} (hb : MeasurePreserving B P (bayesianBootstrap x i))
    (hg : Measurable G) (hi : Integrable G α) (hp : ∀ x, 0 ≤ G x) :
    ∀ᵐ z ∂augment D P (α.real univ) n, 0 ≤ perturb G B z ∧
      ∀ f : X → ℝ, Measurable f → (∀ t, |f t| ≤ G t) →
        |atMeasure f (lifted B z)-atMeasure f (B z.1.2)| ≤ perturb G B z := by
  have ha : 0 < α.real univ := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have := isProbabilityMeasureBeta ha (by positivity : 0 < (n:ℝ))
  have h₁ := draw_integrable h hi
  have h₂ := hb.quasiMeasurePreserving.ae
    (draw_integrable (isDirichletProcess_bootstrap x i) (counts_integrable x hg))
  have hl : ∀ᵐ z ∂D.prod P,
      Integrable G (z.1 : Measure X) ∧ Integrable G (B z.2 : Measure X) :=
    (Measure.quasiMeasurePreserving_fst.ae h₁).and (Measure.quasiMeasurePreserving_snd.ae h₂)
  unfold augment
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
    Measure.quasiMeasurePreserving_snd.ae (betaMeasure_support (α.real univ) n)] with z hz hv
  exact ⟨mul_nonneg (add_nonneg (atMeasure_nonneg hp _) (atMeasure_nonneg hp _)) hv.1,
    fun f hf hf' => abs_atMeasure_le_atMeasure hz.1 hz.2 hf hf' hv⟩

end NonparametricBayes.BridgeLimit
