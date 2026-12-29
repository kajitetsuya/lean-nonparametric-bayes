/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.PosteriorMixture

/-! # A uniform coupling bound for Dirichlet mixtures
A consequence of GV (2017), Proposition G.10, p. 567 and §4.7, p. 95.
The simultaneous event uses outer probability, avoiding any countable
generation premise on the event class.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem lintegral_betaMeasure_eq_add {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x, ENNReal.ofReal x ∂betaMeasure a b) =
      (a : ℝ≥0∞) / ((a+b : ℝ≥0) : ℝ≥0∞) := by
  have hp := isProbabilityMeasureBeta (show 0 < ((a+1 : ℝ≥0) : ℝ) by positivity)
    (show 0 < (b : ℝ) by exact_mod_cast hb)
  have he := lintegral_betaMeasure_eq ha hb 0
  simp only [Nat.zero_add, pow_one, pow_zero, lintegral_const, measure_univ, mul_one, one_mul] at he
  have hz : ((a+b : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
  exact (ENNReal.mul_div_cancel_right hz ENNReal.coe_ne_top).symm.trans
    (congrArg (fun t => t / ((a+b : ℝ≥0) : ℝ≥0∞)) he)

variable {X : Type*} [MeasurableSpace X]

/-- One realization controls all events by the same weight. -/
theorem abs_measureReal_convexDraw_le (p q : ProbabilityMeasure X) {v : ℝ} (hv : v ∈ Icc 0 1)
    (s : Set X) :
    |(convexDraw ((p,q),v) : Measure X).real s - (q : Measure X).real s| ≤ v := by
  have he : (convexDraw ((p,q),v) : Measure X).real s =
      v * (p : Measure X).real s + (1-v) * (q : Measure X).real s := by
    rw [convexDraw_coe p q hv, Measure.real, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hv.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hv.2)]
    rfl
  rw [he, show v * (p : Measure X).real s + (1-v) * (q : Measure X).real s -
      (q : Measure X).real s = v * ((p : Measure X).real s - (q : Measure X).real s) by ring,
    abs_mul, abs_of_nonneg hv.1]
  apply mul_le_of_le_one_right hv.1
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

/-- Under the product coupling, the outer probability of an eventwise
error at least ε is bounded by the mean old weight divided by ε. -/
theorem betaMixture_uniform_le (D Q : Measure (ProbabilityMeasure X))
    [IsProbabilityMeasure D] [IsProbabilityMeasure Q]
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ((D.prod Q).prod (betaMeasure a b))
      {z | ∃ s : Set X, MeasurableSet s ∧ ε ≤
        |(convexDraw z : Measure X).real s - (z.1.2 : Measure X).real s|} ≤
      (a : ℝ≥0∞) / ((a+b : ℝ≥0) : ℝ≥0∞) / ENNReal.ofReal ε := by
  have hp := isProbabilityMeasureBeta (show 0 < (a : ℝ) by exact_mod_cast ha)
    (show 0 < (b : ℝ) by exact_mod_cast hb)
  let M := (D.prod Q).prod (betaMeasure a b)
  have hm : Measurable (fun z : (ProbabilityMeasure X × ProbabilityMeasure X) × ℝ =>
      ENNReal.ofReal z.2) := measurable_snd.ennreal_ofReal
  have he : (∫⁻ z, ENNReal.ofReal z.2 ∂M) = (a : ℝ≥0∞) / ((a+b : ℝ≥0) : ℝ≥0∞) := by
    rw [← lintegral_map (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal)
      measurable_snd]
    unfold M
    rw [Measure.map_snd_prod, measure_univ, one_smul, lintegral_betaMeasure_eq_add ha hb]
  rw [← he]
  refine le_trans (measure_mono_ae ?_) (meas_ge_le_lintegral_div hm.aemeasurable
    (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (betaMeasure_support a b)] with z hz h
  obtain ⟨s,_,hh⟩ := h
  exact ENNReal.ofReal_le_ofReal (hh.trans (abs_measureReal_convexDraw_le _ _ hz s))

/-- For a nonempty sample the independent product below couples a posterior
draw to a bootstrap draw. Its first image law is identified by
`IsDirichletProcess.posterior_bootstrap`. The bound is uniform in the data. -/
theorem measure_prod_bayesianBootstrap_le {I : Type*} [Fintype I]
    (D : Measure (ProbabilityMeasure X)) [IsProbabilityMeasure D]
    (x : I → X) (i : I) {a : ℝ≥0} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ((D.prod (bayesianBootstrap x i)).prod (betaMeasure a (Fintype.card I)))
      {z | ∃ s : Set X, MeasurableSet s ∧ ε ≤
        |(convexDraw z : Measure X).real s - (z.1.2 : Measure X).real s|} ≤
      (a : ℝ≥0∞) / ((a : ℝ≥0∞) + Fintype.card I) / ENNReal.ofReal ε := by
  have : Nonempty I := ⟨i⟩
  have hn : 0 < (Fintype.card I : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  simpa using betaMixture_uniform_le D (bayesianBootstrap x i) ha hn hε

end NonparametricBayes
