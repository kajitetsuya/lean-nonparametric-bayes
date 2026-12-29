/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.LiftedDraw

/-! # The mean of the common envelope error
GV (2017), Theorem 12.2. The empirical contribution to the error is the
sample mean of the envelope. Only a first moment of that envelope
is used by the coupling.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {α : Measure X} [IsFiniteMeasure α] {D : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure D] {P : Measure U} [IsProbabilityMeasure P] {n : ℕ}
    {B : U → ProbabilityMeasure X} {G : X → ℝ}

/-- The sample mean of `G`. -/
def empirical (G : X → ℝ) (x : Fin n → X) := (n:ℝ)⁻¹ * ∑ i, G (x i)
def allowance (a : ℝ) (n : ℕ) (b c : ℝ) := (b+c)*(a/(a+n))

theorem integrable_add_mul_snd_and_integral_prod_eq {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Y → ℝ} {g : Z → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    let M := (μ.prod ν).prod (betaMeasure a b)
    let e := fun z : (Y × Z) × ℝ => (f z.1.1+g z.1.2)*z.2
    Integrable e M ∧ (∫ z, e z ∂M) =
      ((∫ y, f y ∂μ)+(∫ y, g y ∂ν))*((a:ℝ)/(a+(b:ℝ))) := by
  have := isProbabilityMeasureBeta (by exact_mod_cast ha : 0 < (a:ℝ))
    (by exact_mod_cast hb : 0 < (b:ℝ))
  have hi : Integrable (fun z : Y × Z => f z.1) (μ.prod ν) :=
    measurePreserving_fst.integrable_comp_of_integrable hf
  have hj : Integrable (fun z : Y × Z => g z.2) (μ.prod ν) :=
    measurePreserving_snd.integrable_comp_of_integrable hg
  have ht : Integrable (fun t => t) (betaMeasure a b) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [betaMeasure_support a b] with t h
    rw [Real.norm_of_nonneg h.1];exact h.2
  refine ⟨(hi.add hj).mul_prod ht,?_⟩
  rw [integral_prod_mul (fun z : Y × Z => f z.1+g z.2) (fun t => t),
    integral_add hi hj,integral_fun_fst,integral_fun_snd,
    probReal_univ,probReal_univ,one_smul,one_smul,integral_betaMeasure_eq_add ha hb]

theorem integrable_perturb_and_integral_augment_eq_allowance (h : IsDirichletProcess α D)
    {x : Fin n → X} {i : Fin n} (hb : MeasurePreserving B P (bayesianBootstrap x i))
    (hg : Measurable G) (hi : Integrable G α) (hp : ∀ x, 0 ≤ G x) :
    Integrable (perturb G B) (augment D P (α.real univ) n) ∧
    (∫ z, perturb G B z ∂augment D P (α.real univ) n) =
      allowance (α.real univ) n (∫ p, atMeasure G p ∂D) (empirical G x) := by
  have h₁ := envelope_integrable h hi hp
  have h₂ := envelope_integrable (isDirichletProcess_bootstrap x i) (counts_integrable x hg) hp
  have he : (∫ u, atMeasure G (B u) ∂P) = empirical G x := by
    rw [← integral_map hb.measurable.aemeasurable (measurable_atMeasure hg).aestronglyMeasurable,
      hb.map_eq]
    unfold atMeasure empirical
    simpa only [Fintype.card_fin] using integral_bayesianBootstrap_eq x i hg
  have hx : Integrable (fun u => atMeasure G (B u)) P := hb.integrable_comp_of_integrable h₂
  have ht :=
      integrable_add_mul_snd_and_integral_prod_eq h₁ hx
        (ENNReal.toNNReal_pos h.1 (measure_ne_top _ _))
    (by exact_mod_cast Nat.zero_lt_of_lt i.isLt : 0 < (n:ℝ≥0))
  simp only [NNReal.coe_natCast] at ht
  rw [he] at ht
  exact ht

end NonparametricBayes.BridgeLimit
