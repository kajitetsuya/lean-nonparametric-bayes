/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.VariationLimit

/-! # A symmetric criterion for normal approximation in total variation
GV (2017), Theorem 12.17, p. 386. Means and variances of both laws may change. The variance imbalance and squared centering discrepancy are normalized by the sum of the two variances.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {A : Type*} {l : Filter A}

theorem normalOverlap_eq_sqrt (m u : ℝ) {v w : ℝ≥0} (hv : 0 < v) (hw : 0 < w) :
    normalOverlap m u v w =
      √(√(1-|((v:ℝ)-w)/((v:ℝ)+w)|^2))*exp (-(((m-u)^2/((v:ℝ)+w))/4)) := by
  have hs : 0 < (v:ℝ)+w := by positivity
  have h : 1-|((v:ℝ)-w)/((v:ℝ)+w)|^2 = (2*√(v:ℝ)*√(w:ℝ)/((v:ℝ)+w))^2 := by
    rw [sq_abs,div_pow,div_pow,mul_pow,mul_pow,sq_sqrt v.coe_nonneg,sq_sqrt w.coe_nonneg]
    field_simp
    ring
  unfold normalOverlap
  rw [h,sqrt_sq (by positivity),neg_div]
  congr 3
  field_simp

theorem tendsto_tvDist_gaussianReal_iff {m u : A → ℝ} {v w : A → ℝ≥0}
    (hp : ∀ᶠ n in l, 0 < v n ∧ 0 < w n) :
    Tendsto (fun n => tvDist (gaussianReal (m n) (v n)) (gaussianReal (u n) (w n))) l (𝓝 0) ↔
    Tendsto (fun n => |((v n:ℝ)-w n)/((v n:ℝ)+w n)|) l (𝓝 0) ∧
    Tendsto (fun n => (m n-u n)^2/((v n:ℝ)+w n)) l (𝓝 0) := by
  rw [variation_iff (fun n => gaussianReal (m n) (v n)) (fun n => gaussianReal (u n) (w n))]
  refine Iff.trans (tendsto_congr' ?_) (tendsto_sqrt_iff ?_ (.of_forall fun n => by positivity))
  · filter_upwards [hp] with n hn
    rw [affinity_eq_normalOverlap _ _ hn.1.ne' hn.2.ne',normalOverlap_eq_sqrt _ _ hn.1 hn.2]
  filter_upwards [hp] with n hn
  have hv : 0 < (v n:ℝ) := hn.1
  have hw : 0 < (w n:ℝ) := hn.2
  refine ⟨abs_nonneg _,?_⟩
  rw [abs_div,abs_of_pos (add_pos hv hw),div_le_one (by positivity),abs_le]
  constructor <;> linarith

end NonparametricBayes.WhiteNoise
