/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.TypicalTruth
public import NonparametricBayes.PolyaTree.ParameterPosterior
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # A coupling for convergence in prior probability
GV (2017), Theorem 12.17(iii), p. 386. Match the one-row laws of the bias. The auxiliary common Gaussian does not assert simultaneous equality over rows at a single random truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v w : ℕ → ℝ≥0} {m : ℕ → Ω → ℝ}

def compareMean (v w : ℝ≥0) (x : ℝ) :=
  tvDist (gaussianReal x v) (gaussianReal 0 w)

theorem measurable_compareMean (v w : ℝ≥0) : Measurable (compareMean v w) :=
  measurable_tv_kernel (normalKernel (measurable_id (α := ℝ)) (measurable_const (a := v)))
    (Kernel.const ℝ (gaussianReal 0 w))

theorem measurePreserving_sqrt_mul (u : ℝ≥0) : MeasurePreserving (fun z : ℝ => √(u:ℝ)*z)
    (gaussianReal 0 1) (gaussianReal 0 u) := by
  refine ⟨by fun_prop,?_⟩
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  exact NNReal.eq (sq_sqrt u.coe_nonneg)

theorem tendstoInMeasure_compareMean {b : ℝ} (hb : 0 < b)
    (hv : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 b))
    (hw : Tendsto (fun n => (w n:ℝ)) atTop (𝓝 b))
    (hu : Tendsto (fun n => (u n:ℝ)) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, MeasurePreserving (m n) μ (gaussianReal 0 (u n))) :
    TendstoInMeasure μ (fun n x => compareMean (v n) (w n) (m n x)) atTop (fun _ => 0) := by
  let Z := fun n (z : ℝ) => compareMean (v n) (w n) (√(u n:ℝ)*z)
  have hz (n) : Measurable (Z n) :=
    (measurable_compareMean _ _).comp (measurePreserving_sqrt_mul (u n)).measurable
  have ht : TendstoInMeasure (gaussianReal 0 1) Z atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hz n).aestronglyMeasurable)
    refine ae_of_all _ fun z => ?_
    unfold Z compareMean
    apply tendsto_tvDist_gaussianReal hb hv hw
    simpa using hu.sqrt.mul_const z
  refine tendstoInMeasure_iff_norm.mpr fun ε hε =>
    (tendstoInMeasure_iff_norm.mp ht ε hε).congr' ?_
  filter_upwards [hm] with n hn
  let S := {x | ε ≤ ‖compareMean (v n) (w n) x-0‖}
  have hs : MeasurableSet S :=
    measurableSet_le measurable_const ((measurable_compareMean _ _).sub measurable_const).norm
  exact ((measurePreserving_sqrt_mul (u n)).measure_preimage hs.nullMeasurableSet).trans
    (hn.measure_preimage hs.nullMeasurableSet).symm

end NonparametricBayes.WhiteNoise
