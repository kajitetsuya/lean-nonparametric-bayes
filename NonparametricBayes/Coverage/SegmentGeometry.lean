/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.OmittedPosterior

/-! # Geometry of a truth, an accurate center, and an exceptional band
Rousseau and Szabó, arXiv:1609.05067v4, Theorems 1 and 2, PDF pp. 11–14. The distance is the pullback of the real metric under a measurable coordinate. The last part of each segment is compressed into a short interval.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

open scoped Topology

def offset (n : ℝ) := (√n)⁻¹

def project (E : Set Point) (n b : ℝ) (z : Point) :=
  if z ∈ E then offset n+b+z.2/n^2 else stretch n z.1*z.2

def separation (E : Set Point) (n b : ℝ) (z z' : Point) :=
  |project E n b z-project E n b z'|

/-- The reference parameter, with label zero and coordinate zero. -/
def origin : Point := (0,0)
def center (n : ℝ) : Point := (0,offset n)

theorem project_measurable {E : Set Point} (he : MeasurableSet E) (n b : ℝ) :
    Measurable (project E n b) := by
  have hh : Measurable (stretch n) := measurable_of_countable _
  exact Measurable.ite he (measurable_const.add (measurable_snd.div_const _))
    ((hh.comp measurable_fst).mul measurable_snd)

theorem separation_measurable {E : Set Point} (he : MeasurableSet E) (n b : ℝ) (z : Point) :
    Measurable (fun x => separation E n b x z) :=
  continuous_abs.measurable.comp ((project_measurable he n b).sub measurable_const)

theorem separation_triangle (E : Set Point) (n b : ℝ) (x y z : Point) :
    separation E n b x z ≤ separation E n b x y + separation E n b y z :=
  abs_sub_le _ _ _

theorem separation_eq_offset {E : Set Point} {n : ℝ}
    (h : ∀ x, ((0,x) : Point) ∉ E) (b : ℝ) :
    separation E n b origin (center n) = offset n := by
  simp [separation,project,origin,center,h,stretch,offset]

theorem lt_separation_and_separation_le {E : Set Point} {n b : ℝ} (hn : 0 < n) (hb : 0 ≤ b)
    (h : ∀ x, ((0,x) : Point) ∉ E) {z : Point} (hz : z ∈ E) (hx : z.2 ∈ Ioo (0:ℝ) 1) :
    b < separation E n b z (center n) ∧ separation E n b z (center n) ≤ b+1/n^2 := by
  have he : separation E n b z (center n) = |b+z.2/n^2| := by
    simp only [separation,project,center,ite_eq_left hz,ite_eq_right (h _),stretch,
      ite_true,one_mul]
    congr 1
    ring
  have hp := div_pos hx.1 (sq_pos_of_pos hn)
  rw [he,abs_of_pos (add_pos_of_nonneg_of_pos hb hp)]
  exact ⟨lt_add_of_pos_right _ hp,add_le_add le_rfl
    (div_le_div_of_nonneg_right hx.2.le (sq_nonneg _))⟩

theorem eventually_sqrt_lt_offset (L : ℝ) :
    ∀ᶠ n : ℝ in atTop, L*√(log n)*(1/n^2) < offset n := by
  filter_upwards [eventually_gt_atTop (max 1 L)] with n hn
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have h₀ := zero_lt_one.trans h₁
  have hh : √(log n) ≤ √n := sqrt_le_sqrt (by linarith [log_le_sub_one_of_pos h₀])
  have he : L*√(log n) < n*√n := by
    exact (mul_lt_mul_of_pos_right h₂ (sqrt_pos.mpr (log_pos h₁))).trans_le
      (mul_le_mul_of_nonneg_left hh h₀.le)
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right he (show 0 < 1/n^2 by positivity)) ?_
  unfold offset
  have hp := sqrt_pos.mpr h₀
  field_simp
  rw [sq_sqrt h₀.le]

end NonparametricBayes.SieveCoverage
