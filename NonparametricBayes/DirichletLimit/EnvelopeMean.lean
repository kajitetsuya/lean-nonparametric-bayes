/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.OuterSandwich

/-! # Integrable envelopes under Dirichlet and bootstrap draws
GV (2017), Theorem 12.2, pp. 364–365. The perturbation only uses a first
moment under the prior and under the empirical distribution.
The same event handles the entire dominated class.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {G : X → ℝ}

def atMeasure (G : X → ℝ) (p : ProbabilityMeasure X) := ∫ z, G z ∂(p : Measure X)

theorem dp_integrable (h : IsDirichletProcess α D) (hg : Integrable G α) :
    Integrable G (sampleOnce X ∘ₘ D) := by
  have he : sampleOnce X ∘ₘ D = (α univ)⁻¹ • α := by
    ext s hs
    rw [h.measure_bind_sampleOnce_eq hs,smul_apply,smul_eq_mul,ENNReal.div_eq_inv_mul]
  rw [he];exact hg.smul_measure (ENNReal.inv_ne_top.mpr h.1)

theorem draw_integrable (h : IsDirichletProcess α D) (hg : Integrable G α) :
    ∀ᵐ p : ProbabilityMeasure X ∂D, Integrable G (p : Measure X) :=
  Measure.ae_integrable_of_integrable_comp (dp_integrable h hg)

theorem envelope_integrable (h : IsDirichletProcess α D) (hg : Integrable G α)
    (hn : ∀ x, 0 ≤ G x) : Integrable (atMeasure G) D := by
  have hi := Measure.integrable_integral_norm_of_integrable_comp (dp_integrable h hg)
  simp only [Real.norm_of_nonneg (hn _)] at hi
  exact hi

theorem atMeasure_nonneg (hn : ∀ x, 0 ≤ G x) (p : ProbabilityMeasure X) :
    0 ≤ atMeasure G p := integral_nonneg hn

theorem measurable_atMeasure (hg : Measurable G) : Measurable (atMeasure G) :=
  (hg.stronglyMeasurable.integral_kernel (κ := sampleOnce X)).measurable

theorem counts_integrable {I : Type*} [Fintype I] (x : I → X) (hg : Measurable G) :
    Integrable G (∑ i, Measure.dirac (x i)) :=
  integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac' hg.stronglyMeasurable (by finiteness)

theorem abs_atMeasure_le_atMeasure {p q : ProbabilityMeasure X}
    (hp : Integrable G (p : Measure X)) (hq : Integrable G (q : Measure X))
    {f : X → ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ G x)
    {v : ℝ} (hv : v ∈ Icc 0 1) :
    |atMeasure f (convexDraw ((p,q),v))-atMeasure f q| ≤
      (atMeasure G p + atMeasure G q)*v := by
  have hi (r : ProbabilityMeasure X) (hr : Integrable G (r : Measure X)) :
      Integrable f (r : Measure X) :=
    hr.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact h x)
  have he (r : ProbabilityMeasure X) (hr : Integrable G (r : Measure X)) :
      |atMeasure f r| ≤ atMeasure G r :=
    abs_integral_le_integral_abs.trans (integral_mono (hi r hr).abs hr h)
  have hx : atMeasure f (convexDraw ((p,q),v))-atMeasure f q =
      (atMeasure f p - atMeasure f q)*v := by
    unfold atMeasure
    rw [convexDraw_coe p q hv,integral_add_measure
      ((hi p hp).smul_measure ENNReal.ofReal_ne_top) ((hi q hq).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hv.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hv.2),smul_eq_mul,smul_eq_mul]
    ring
  rw [hx,abs_mul,abs_of_nonneg hv.1]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (he p hp) (he q hq))) hv.1

end NonparametricBayes.BridgeLimit
