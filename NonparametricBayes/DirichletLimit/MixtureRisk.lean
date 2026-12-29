/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BootstrapCoupling

/-! # A bounded-test comparison for the Dirichlet posterior
A perturbation estimate for GV (2017), Theorem 12.2, pp. 364–365.
Tests need not be linear functionals. Only a bound on their response
to convex interpolation is used.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem integral_betaMeasure_eq_add {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    (∫ x, x ∂betaMeasure a b) = (a : ℝ) / (a + (b : ℝ)) := by
  rw [integral_eq_lintegral_of_nonneg_ae ((betaMeasure_support a b).mono (fun _ h => h.1))
    measurable_id.aestronglyMeasurable, lintegral_betaMeasure_eq_add ha hb, ENNReal.toReal_div]
  simp only [ENNReal.coe_toReal, NNReal.coe_add]

variable {X : Type*} [MeasurableSpace X]

theorem abs_integral_betaProcessMixture_le_add (D Q : Measure (ProbabilityMeasure X))
    [IsProbabilityMeasure D] [IsProbabilityMeasure Q]
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    {F : ProbabilityMeasure X → ℝ} (hF : Measurable F)
    {B : ℝ} (hB : ∀ p, |F p| ≤ B) {C : ℝ}
    (hC : ∀ p q, ∀ v ∈ Icc (0 : ℝ) 1, |F (convexDraw ((p,q),v)) - F q| ≤ C * v) :
    |(∫ p, F p ∂betaProcessMixture D Q a b) - ∫ q, F q ∂Q| ≤
      C * ((a : ℝ) / (a + (b : ℝ))) := by
  let M := (D.prod Q).prod (betaMeasure a b)
  let Z := (ProbabilityMeasure X × ProbabilityMeasure X) × ℝ
  have hp := isProbabilityMeasureBeta (show 0 < (a : ℝ) by exact_mod_cast ha)
    (show 0 < (b : ℝ) by exact_mod_cast hb)
  have hv : ∀ᵐ z ∂M, z.2 ∈ Icc 0 1 :=
    Measure.quasiMeasurePreserving_snd.ae (betaMeasure_support a b)
  have ht : M.map (fun z => z.1.2) = Q := by
    change M.map (Prod.snd ∘ Prod.fst) = _
    unfold M
    rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have he : (∫ q, F q ∂Q) = ∫ z, F z.1.2 ∂M := by
    exact (congrArg (fun μ => ∫ q, F q ∂μ) ht.symm).trans
      (integral_map measurable_fst.snd.aemeasurable hF.aestronglyMeasurable)
  have hi (g : Z → ProbabilityMeasure X) (hg : Measurable g) :
      Integrable (fun z => F (g z)) M :=
    Integrable.of_bound (hF.comp hg).aestronglyMeasurable B
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB _)
  have hj : Integrable (fun z : Z => z.2) M := by
    apply Integrable.of_bound measurable_snd.aestronglyMeasurable 1
    filter_upwards [hv] with z hz
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2
  have hm : (∫ z, z.2 ∂M) = (a : ℝ) / (a + (b : ℝ)) := by
    rw [← integral_map (f := fun t : ℝ => t) measurable_snd.aemeasurable measurable_id.aestronglyMeasurable]
    unfold M
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact integral_betaMeasure_eq_add ha hb
  rw [he, betaProcessMixture, integral_map measurable_convexDraw.aemeasurable
    hF.aestronglyMeasurable, ← integral_sub (hi _ measurable_convexDraw) (hi _ measurable_fst.snd)]
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono_ae ((hi _ measurable_convexDraw).sub (hi _ measurable_fst.snd)).abs
    (hj.const_mul C) ?_).trans_eq ?_
  · filter_upwards [hv] with z hz using hC z.1.1 z.1.2 _ hz
  rw [integral_const_mul, hm]

/-- Every uniformly bounded measurable observable changes by at most
twice its bound times the mixing fraction. -/
theorem abs_integral_convexDraw_le_two_mul (p q : ProbabilityMeasure X)
    {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {v : ℝ} (hv : v ∈ Icc 0 1) :
    |(∫ t, f t ∂(convexDraw ((p,q),v) : Measure X)) - ∫ t, f t ∂(q : Measure X)| ≤
      2 * B * v := by
  have hi (P : ProbabilityMeasure X) : Integrable f (P : Measure X) :=
    Integrable.of_bound hf.aestronglyMeasurable B
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  have he (P : ProbabilityMeasure X) : |∫ t, f t ∂(P : Measure X)| ≤ B :=
    abs_integral_le_integral_abs.trans ((integral_mono (hi P).abs
      (integrable_const B) hB).trans_eq (by simp))
  rw [convexDraw_coe p q hv, integral_add_measure
    ((hi p).smul_measure ENNReal.ofReal_ne_top) ((hi q).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hv.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hv.2), smul_eq_mul, smul_eq_mul]
  have hh (x y : ℝ) : v*x+(1-v)*y-y = (x-y)*v := by ring
  rw [hh, abs_mul, abs_of_nonneg hv.1]
  apply mul_le_mul_of_nonneg_right _ hv.1
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (he p) (he q))

end NonparametricBayes
