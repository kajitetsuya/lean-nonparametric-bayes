/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.GaussianSeriesLaw

/-! # Coefficient functionals of nonidentical Gaussian products
GV (2017), (12.24), pp. 385–386. We specify a single measurable representative. Ordered convergence of the mean series and summability of the variance suffice.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

def linearSeries (c x : ℕ → ℝ) := ordered fun i => c i*x i

theorem measurable_linearSeries (c : ℕ → ℝ) : Measurable (linearSeries c) :=
  ordered_measurable.comp (show Measurable fun (x : ℕ → ℝ) i => c i*x i by fun_prop)

/-- The coefficients `c` have finite variance for the prior with variances `w`. -/
def compatible (c : ℕ → ℝ) (w : ℕ → ℝ≥0) := Summable fun i => c i^2*(w i:ℝ)

def spread (c : ℕ → ℝ) (w : ℕ → ℝ≥0) := (∑' i, c i^2*(w i:ℝ)).toNNReal

theorem spread_coe (c : ℕ → ℝ) (w : ℕ → ℝ≥0) :
    (spread c w:ℝ) = ∑' i, c i^2*(w i:ℝ) :=
  Real.coe_toNNReal _ (tsum_nonneg fun i => by positivity)

theorem sumsTo.add {x y : ℕ → ℝ} {a b : ℝ} (hx : sumsTo x a) (hy : sumsTo y b) :
    sumsTo (fun i => x i+y i) (a+b) := by
  unfold sumsTo prefixSum at *
  simp_rw [Finset.sum_add_distrib]
  exact hx.add hy

theorem sumsTo.scale {x : ℕ → ℝ} {a : ℝ} (hx : sumsTo x a) (r : ℝ) :
    sumsTo (fun i => r*x i) (r*a) := by
  unfold sumsTo prefixSum at *
  simp_rw [← Finset.mul_sum]
  exact hx.const_mul r

theorem functional_law {c m : ℕ → ℝ} {w : ℕ → ℝ≥0} {a : ℝ}
    (hc : compatible c w) (ha : sumsTo (fun i => c i*m i) a) :
    (∀ᵐ x ∂sequenceLaw m w, sumsTo (fun i => c i*x i) (linearSeries c x)) ∧
    MeasurePreserving (linearSeries c) (sequenceLaw m w) (gaussianReal a (spread c w)) := by
  let P := sequenceLaw m w
  let f := fun i (x : ℕ → ℝ) => c i*(x i-m i)
  let u := fun i => squared (c i)*w i
  have hm (i) : Measurable (f i) := by unfold f;fun_prop
  have hi : iIndepFun f P :=
    iIndepFun_infinitePi (X := fun i x => c i*(x-m i)) (by fun_prop)
  have hf (i) : HasLaw (f i) (gaussianReal 0 (u i)) P := by
    have hh : HasLaw (fun x : ℕ → ℝ => x i) (gaussianReal (m i) (w i)) P :=
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval_infinitePi (fun j => gaussianReal (m j) (w j)) i).map_eq⟩
    simpa only [sub_self,mul_zero] using! gaussianReal_const_mul (gaussianReal_sub_const hh (m i)) (c i)
  have hu : Summable fun i => (u i:ℝ) := hc
  let Z := fun x => ordered fun i => f i x
  have hz : MeasurePreserving Z P (gaussianReal 0 (spread c w)) :=
    measurePreserving_ordered hm hi hf hu
  have ht : ∀ᵐ x ∂P, sumsTo (fun i => c i*x i) (a+Z x) := by
    filter_upwards [ae_sumsTo_independent_gaussian hm hi hf hu] with x hx
    have he : (fun i => c i*x i) = fun i => c i*m i + f i x := by
      funext i
      unfold f
      ring
    rw [he]
    exact ha.add hx
  refine ⟨ht.mono fun x hx => ?_,measurable_linearSeries c,?_⟩
  · unfold linearSeries
    rw [hx.ordered_eq]
    exact hx
  have he : linearSeries c =ᵐ[P] (a+·) ∘ Z := ht.mono fun x hx => hx.ordered_eq
  rw [Measure.map_congr he,← Measure.map_map (by fun_prop) hz.measurable,
    hz.map_eq,gaussianReal_map_const_add,zero_add]

end NonparametricBayes.WhiteNoise
