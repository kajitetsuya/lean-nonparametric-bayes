/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import NonparametricBayes.Series.BoundedTilt

/-! # The intrinsic coefficient space of a log series
GV (2017), §9.1, pp. 233–235 and (9.1). The parameter is in the
sum-zero subspace with the induced Euclidean norm. A constant shift
can only increase the squared coefficient norm.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes

/-- The subspace of coefficient vectors that sum to zero. -/
def centeredSpace (I : Type*) [Fintype I] : Submodule ℝ (EuclideanSpace ℝ I) where
  carrier := {u | ∑ i, u i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change ∑ i, (u i + v i) = 0
    rw [Finset.sum_add_distrib,show ∑ i, u i = 0 from hu,show ∑ i, v i = 0 from hv,add_zero]
  smul_mem' := by
    intro c u hu
    change ∑ i, c * u i = 0
    rw [← Finset.mul_sum,show ∑ i, u i = 0 from hu,mul_zero]

variable {I X : Type*} [Fintype I]

theorem finrank_real_le_card (I : Type*) [Fintype I] :
    Module.finrank ℝ (centeredSpace I) ≤ Fintype.card I :=
  (centeredSpace I).finrank_le.trans_eq finrank_euclideanSpace

theorem centered_dist_sq (u v : centeredSpace I) :
    dist u v ^ 2 = ∑ i, (u.val i-v.val i)^2 := by
  rw [dist_eq_norm]
  exact EuclideanSpace.real_norm_sq_eq (u.val-v.val)

theorem centered_dist_shift_le (u v : centeredSpace I) (c : ℝ) :
    dist u v ^ 2 ≤ ∑ i, (u.val i-v.val i-c)^2 := by
  have he : ∑ i, (u.val i-v.val i) = 0 := (u-v).property
  have ha : ∑ i, (u.val i-v.val i-c)^2 =
      dist u v ^ 2 + ∑ _i : I, c^2 := by
    rw [centered_dist_sq]
    simp_rw [show ∀ t : ℝ, (t-c)^2 = t^2 - 2*c*t + c^2 by intro t; ring]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,he,mul_zero,sub_zero]
  rw [ha]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The sum-zero coefficient vectors with entries at most `M` in absolute value. -/
def seriesBox (I : Type*) [Fintype I] (M : ℝ) : Set (centeredSpace I) :=
  {u | ∀ i, |u.val i| ≤ M}

theorem convex_seriesBox (I : Type*) [Fintype I] (M : ℝ) : Convex ℝ (seriesBox I M) := by
  intro u hu v hv a b ha hb he i
  change |a*u.val i+b*v.val i| ≤ M
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hu i) ha)
    (mul_le_mul_of_nonneg_left (hv i) hb)).trans_eq (by rw [← add_mul,he,one_mul])

theorem continuous_centered_coordinate (i : I) :
    Continuous (fun u : centeredSpace I => u.val i) :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal

theorem closed_seriesBox (I : Type*) [Fintype I] (M : ℝ) : IsClosed (seriesBox I M) := by
  unfold seriesBox
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (continuous_centered_coordinate i).abs continuous_const

/-- The finite linear combination of the basis functions `B i` with coefficients `u i`. -/
def basisSeries (B : I → X → ℝ) (u : I → ℝ) (x : X) : ℝ := ∑ i, u i * B i x

/-- The series with basis `B` and sum-zero coefficients `u`. -/
def centeredSeries (B : I → X → ℝ) (u : centeredSpace I) := basisSeries B u.val

theorem basisSeries_sub_const {B : I → X → ℝ} {x : X} (h : ∑ i, B i x = 1)
    (u v : I → ℝ) (c : ℝ) :
    basisSeries B u x-basisSeries B v x-c = basisSeries B (fun i => u i-v i-c) x := by
  simp only [basisSeries,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h,mul_one]

theorem basisSeries_abs_le {B : I → X → ℝ} {x : X} (hn : ∀ i, 0 ≤ B i x)
    (h : ∑ i, B i x = 1) {u : I → ℝ} {M : ℝ} (hu : ∀ i, |u i| ≤ M) :
    |basisSeries B u x| ≤ M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, M*B i x := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_right (hu i) (hn i)
    _ = M := by rw [← Finset.mul_sum,h,mul_one]

end NonparametricBayes
