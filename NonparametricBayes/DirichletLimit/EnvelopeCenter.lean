/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.PerturbMean

/-! # Centering by the actual posterior mean with an integrable envelope
GV (2017), Theorem 12.2. The difference between the centers is bounded
by the same expected envelope error that controls the posterior
draw. There is no uniform bound on the observations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] [IsProbabilityMeasure Q]
    {n : ℕ} {G f : X → ℝ}

def center (Q : Measure (ProbabilityMeasure X)) (f : X → ℝ) := ∫ p, atMeasure f p ∂Q
def charge (α : Measure X) (D : Measure (ProbabilityMeasure X)) (G : X → ℝ) (x : Fin n → X) :=
  allowance (α.real univ) n (center D G) (empirical G x)

theorem center_eq (h : IsDirichletProcess α D) (hf : Integrable f α) :
    center D f = (∫ z, f z ∂α) / α.real univ := by
  have he : sampleOnce X ∘ₘ D = (α univ)⁻¹ • α := by
    ext s hs
    rw [h.measure_bind_sampleOnce_eq hs,smul_apply,smul_eq_mul,ENNReal.div_eq_inv_mul]
  unfold center atMeasure
  rw [predictive_integral D (dp_integrable h hf),he,integral_smul_measure,
    ENNReal.toReal_inv,smul_eq_mul,mul_comm,div_eq_mul_inv,measureReal_def]

theorem center_sub_empirical_eq_center (h : IsDirichletProcess α D)
    {x : Fin n → X} (hn : 0 < n)
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    (hf : Measurable f) (hi : Integrable f α) :
    center Q f - empirical f x =
      (center D f - empirical f x)*(α.real univ/(α.real univ+n)) := by
  have ha := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  change 0 < α.real univ at ha
  have he : (α+∑ j, Measure.dirac (x j)).real univ = α.real univ+n := by
    simp [measureReal_def,ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.natCast_ne_top _)]
  rw [center_eq hq (hi.add_measure (counts_integrable x hf)),he,center_eq h hi,
    integral_add_measure hi (counts_integrable x hf),
    integral_finsetSum_measure (fun j _ => integrable_dirac' hf.stronglyMeasurable (by finiteness)),
    empirical]
  simp only [integral_dirac' _ _ hf.stronglyMeasurable]
  field_simp
  ring

theorem abs_center_le_charge (h : IsDirichletProcess α D)
    {x : Fin n → X} (hn : 0 < n)
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    (hg : Integrable G α) (hf : Measurable f) (hF : ∀ z, |f z| ≤ G z) :
    |center Q f-empirical f x| ≤ charge α D G x := by
  have hi := hg.mono' hf.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs];exact hF z)
  have ha := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  change 0 < α.real univ at ha
  have h₁ : |center D f| ≤ center D G := by
    rw [center_eq h hi,center_eq h hg,abs_div,abs_of_pos ha]
    exact div_le_div_of_nonneg_right
      (abs_integral_le_integral_abs.trans (integral_mono hi.abs hg hF)) ha.le
  have h₂ : |empirical f x| ≤ empirical G x := by
    rw [empirical,empirical,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hF _)) (by positivity)
  rw [center_sub_empirical_eq_center h hn hq hf hi,charge,allowance,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ α.real univ/(α.real univ+n))]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂)) (by positivity)

end NonparametricBayes.BridgeLimit
