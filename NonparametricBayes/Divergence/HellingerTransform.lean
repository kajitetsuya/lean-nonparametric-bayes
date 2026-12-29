/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.GeometricKernel
public import NonparametricBayes.Divergence.Affinity

/-! # Hellinger transform of finite measures
GV (2017), (B.5)–(B.7), Lemma B.5, pp. 520–521. All endpoints are
common-support limits. The reference measure may be infinite.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q R : Measure X}

theorem geometricKernel_scale_eq {p q a : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (t : ℝ) :
    a * geometricKernel p q t = geometricKernel (p*a) (q*a) t := by
  rcases ha.eq_or_lt with e|ha
  · subst a; simp [geometricKernel]
  rcases hp.eq_or_lt with e|hp
  · subst p; simp [geometricKernel]
  rcases hq.eq_or_lt with e|hq
  · subst q; simp [geometricKernel]
  simp only [geometricKernel,ite_eq_left (And.intro hp hq),
    ite_eq_left (And.intro (mul_pos hp ha) (mul_pos hq ha)),
    Real.log_mul hp.ne' ha.ne',Real.log_mul hq.ne' ha.ne']
  rw [show t * (log p + log a) + (1 - t) * (log q + log a) =
    log a + (t * log p + (1 - t) * log q) by ring,exp_add (log a),exp_log ha]

def transformDensity (P Q R : Measure X) (t : ℝ) (x : X) : ℝ :=
  geometricKernel (P.rnDeriv R x).toReal (Q.rnDeriv R x).toReal t

/-- Use on the unit interval. At zero and one this is the mass of
the corresponding law on the common support. -/
def hellingerTransform (P Q : Measure X) (t : ℝ) :=
  ∫ x, transformDensity P Q (P+Q) t x ∂(P+Q)

theorem measurable_transformDensity (P Q R : Measure X) (t : ℝ) :
    Measurable (transformDensity P Q R t) :=
  measurable_geometricKernel (Measure.measurable_rnDeriv _ _).ennreal_toReal
    (Measure.measurable_rnDeriv _ _).ennreal_toReal t

variable [IsFiniteMeasure P] [IsFiniteMeasure Q]

theorem integrable_transformDensity (P Q R : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite R]
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Integrable (transformDensity P Q R t) R := by
  have hi : Integrable (fun x => (P.rnDeriv R x).toReal) R := Measure.integrable_toReal_rnDeriv
  have hj : Integrable (fun x => (Q.rnDeriv R x).toReal) R := Measure.integrable_toReal_rnDeriv
  refine (hi.add hj).mono' (measurable_transformDensity P Q R t).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  unfold transformDensity
  rw [Real.norm_of_nonneg (geometricKernel_nonneg _ _ _)]
  exact geometricKernel_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht

theorem hellingerTransform_eq_integral_transformDensity [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R)
    (t : ℝ) :
    hellingerTransform P Q t = ∫ x, transformDensity P Q R t x ∂R := by
  have h₁ : P ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have h₂ : Q ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  rw [hellingerTransform, ← integral_toReal_rnDeriv_mul (hp.add_left hq)]
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := R) h₁,
    Measure.rnDeriv_mul_rnDeriv (κ := R) h₂] with x hx hy
  simp only [Pi.mul_apply] at hx hy
  rw [transformDensity,transformDensity,
    geometricKernel_scale_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.toReal_mul,← ENNReal.toReal_mul,hx,hy]

theorem transform_integral_eq [SigmaFinite R] (hp : P ≪ R) (hq : Q ≪ R)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    hellingerTransform P Q t =
      ∫ x, (P.rnDeriv R x).toReal ^ t * (Q.rnDeriv R x).toReal ^ (1-t) ∂R := by
  rw [hellingerTransform_eq_integral_transformDensity hp hq]
  exact integral_congr_ae (Eventually.of_forall fun _ =>
    geometricKernel_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg ht)

theorem transform_symm (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (t : ℝ) :
    hellingerTransform P Q t = hellingerTransform Q P (1-t) := by
  have hp : P ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hq : Q ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  rw [hellingerTransform_eq_integral_transformDensity hp hq,
      hellingerTransform_eq_integral_transformDensity hq hp]
  exact integral_congr_ae (Eventually.of_forall fun _ => geometricKernel_symm _ _ _)

theorem transform_nonneg (P Q : Measure X) (t : ℝ) :
    0 ≤ hellingerTransform P Q t :=
  integral_nonneg (fun _ => geometricKernel_nonneg _ _ _)

end NonparametricBayes
