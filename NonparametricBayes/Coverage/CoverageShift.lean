/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScalarConsistency

/-! # Exact standardized sampling coverage
The normal model of GV (2017), p. 383. The sampling standard deviation of the posterior center and the posterior standard deviation enter separately.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.CredibleInterval

open scoped Topology
variable {w v : ℝ≥0}

def factor (w v : ℝ≥0) := √(v:ℝ)/(w:ℝ)

theorem shrinkage_pos (hw : 0 < w) (v : ℝ≥0) : 0 < shrinkage w v := by
  unfold shrinkage;positivity

theorem one_sub_shrinkage_eq_factor_mul (t : ℝ) (hw : 0 < w) (hv : 0 < v) :
    (1-shrinkage w v)*t/(shrinkage w v*√(v:ℝ)) = factor w v*t := by
  have ha : 0 < (w:ℝ)+v := by positivity
  unfold shrinkage factor
  field_simp
  nlinarith only [congrArg (fun x => x*t) (sq_sqrt v.coe_nonneg)]

theorem covers_iff (hw : 0 < w) (hv : 0 < v) (t z x : ℝ) :
    t ∈ credible w v z (t+√(v:ℝ)*x) ↔ |factor w v*t-x| ≤ z/√(shrinkage w v) := by
  have ha := shrinkage_pos hw v
  have hp : 0 < shrinkage w v * √(v:ℝ) := by positivity
  have h₁ : t-shrinkMean 0 w v (t+√(v:ℝ)*x) =
      (shrinkage w v*√(v:ℝ))*(factor w v*t-x) := by
    rw [← one_sub_shrinkage_eq_factor_mul t hw hv,mul_sub,mul_div_cancel₀ _ hp.ne',shrinkMean]
    ring
  have h₂ : z*√(shrinkVariance w v:ℝ) =
      (shrinkage w v*√(v:ℝ))*(z/√(shrinkage w v)) := by
    rw [shrinkVariance_eq_shrinkage_mul,sqrt_mul ha.le]
    field_simp
    rw [sq_sqrt ha.le]
  rw [credible,mem_interval_iff_abs_sub_le_sqrt,h₁,abs_mul,abs_of_pos hp,h₂,
      mul_le_mul_iff_right₀ hp]

theorem exact_coverage (hw : 0 < w) (hv : 0 < v) (t z : ℝ) :
    gaussianReal t v (covers w v z t) =
      gaussianReal 0 1 {x | |factor w v*t-x| ≤ z/√(shrinkage w v)} := by
  rw [← (measurePreserving_add_sqrt_mul t v).map_eq,
      Measure.map_apply (by fun_prop) (measurableSet_covers _ _ _ _)]
  exact congrArg (gaussianReal 0 1) (Set.ext fun x => covers_iff hw hv t z x)

theorem tendsto_escape {b r : ℕ → ℝ} {a : ℝ} (hb : Tendsto (fun n => |b n|) atTop atTop)
    (hr : Tendsto r atTop (𝓝 a)) (P : Measure ℝ) [IsProbabilityMeasure P] :
    Tendsto (fun n => P {x | |b n-x| ≤ r n}) atTop (𝓝 0) := by
  let f := fun n => {x | |b n-x| ≤ r n}.indicator (fun _ => (1:ℝ))
  have hm (n) : Measurable (f n) :=
    measurable_const.indicator (measurableSet_le (by fun_prop) measurable_const)
  have h : TendstoInMeasure P f atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
    refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [hb.eventually (eventually_gt_atTop (a+1+|x|)),
      hr.eventually (gt_mem_nhds (lt_add_one a))] with n hn hn'
    have hx : r n < |b n-x| := by linarith [abs_sub_abs_le_abs_sub (b n) x]
    exact (indicator_of_notMem (show x ∉ {z | |b n-z| ≤ r n} from not_le.mpr hx) _).symm
  refine (tendstoInMeasure_iff_norm.mp h 1 one_pos).congr fun n => ?_
  congr 1
  ext x
  by_cases hx : |b n-x| ≤ r n <;> simp [f,indicator,hx]

end NonparametricBayes.CredibleInterval
