/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.HellingerTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convexity and endpoint masses
GV (2017), Lemma B.5, pp. 520–521. No common-support hypothesis.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {P Q R : Measure X}
  [IsFiniteMeasure P] [IsFiniteMeasure Q]

theorem convexOn_transform (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ConvexOn ℝ (Icc 0 1) (hellingerTransform P Q) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Icc (0:ℝ) 1) hx hy ha hb hab
  have hi := integrable_transformDensity P Q (P+Q) hx
  have hj := integrable_transformDensity P Q (P+Q) hy
  unfold hellingerTransform
  rw [smul_eq_mul a (∫ _, _ ∂_), smul_eq_mul b (∫ _, _ ∂_),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul a) (hj.const_mul b)]
  refine integral_mono (integrable_transformDensity P Q (P+Q) hz)
    ((hi.const_mul a).add (hj.const_mul b)) ?_
  intro w
  exact (convexOn_geometricKernel _ _).2 (mem_univ x) (mem_univ y) ha hb hab

theorem continuousOn_hellingerTransform (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ContinuousOn (hellingerTransform P Q) (Icc 0 1) := by
  intro t _
  let R := P+Q
  have hp : Integrable (fun x => (P.rnDeriv R x).toReal) R := Measure.integrable_toReal_rnDeriv
  have hq : Integrable (fun x => (Q.rnDeriv R x).toReal) R := Measure.integrable_toReal_rnDeriv
  refine tendsto_integral_filter_of_dominated_convergence (μ := R)
    (F := transformDensity P Q R) (f := transformDensity P Q R t)
    (fun x => (P.rnDeriv R x).toReal + (Q.rnDeriv R x).toReal)
    (Eventually.of_forall fun s => (measurable_transformDensity P Q R s).aestronglyMeasurable)
    ?_ (hp.add hq) (Eventually.of_forall fun _ =>
      (geometricKernel_continuous _ _).continuousAt.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine Eventually.of_forall fun x => ?_
  unfold transformDensity
  rw [Real.norm_of_nonneg (geometricKernel_nonneg _ _ _)]
  exact geometricKernel_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hs

theorem transform_zero_eq [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R) :
    hellingerTransform P Q 0 = Q.real {x | 0 < (P.rnDeriv R x).toReal} := by
  rw [hellingerTransform_eq_integral_transformDensity hp hq,← Measure.setIntegral_toReal_rnDeriv hq,
    ← integral_indicator (measurableSet_lt measurable_const
      (Measure.measurable_rnDeriv P R).ennreal_toReal)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [transformDensity, geometricKernel_zero ENNReal.toReal_nonneg,
    Set.indicator_apply,Set.mem_ofPred_eq]

theorem transform_one_eq [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R) :
    hellingerTransform P Q 1 = P.real {x | 0 < (Q.rnDeriv R x).toReal} := by
  rw [transform_symm,sub_self,transform_zero_eq hq hp]

theorem tendsto_transform_right [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R) :
    Tendsto (hellingerTransform P Q) (𝓝[>] 0)
      (𝓝 (Q.real {x | 0 < (P.rnDeriv R x).toReal})) := by
  rw [← transform_zero_eq hp hq]
  exact (continuousOn_hellingerTransform P Q).continuousWithinAt
    (left_mem_Icc.mpr zero_le_one) |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)

theorem tendsto_transform_left [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R) :
    Tendsto (hellingerTransform P Q) (𝓝[<] 1)
      (𝓝 (P.real {x | 0 < (Q.rnDeriv R x).toReal})) := by
  rw [← transform_one_eq hp hq]
  exact (continuousOn_hellingerTransform P Q).continuousWithinAt
    (right_mem_Icc.mpr zero_le_one) |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT zero_lt_one)

end NonparametricBayes
