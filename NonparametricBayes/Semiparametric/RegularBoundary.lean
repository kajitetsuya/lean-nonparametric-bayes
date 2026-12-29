/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SquaredFunctional

/-! # A zero-variance failure in a regular model
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF pp. 19–20. Use s = √n, α = a², Gaussian location with variance s⁻², and a uniform prior on (0,s⁻¹). The square functional has derivative zero at zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

variable {s : ℕ → ℝ} {a : ℝ}

theorem tendsto_quadratic_local (hs : Tendsto s atTop atTop) (h : ℝ) :
    Tendsto (fun n => s n*(h/s n)^2) atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := h^2) |>.div_atTop hs).congr' ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  field_simp

theorem shapeLimit_squarePosterior {I : Type*} {l : Filter I} (u : I → ℝ) (y : I → ℝ)
    (hu : Tendsto u l atTop) (ha : 0 < a) :
    shapeLimit l (fun i => squarePosterior (u i) a (y i)) u (fun _ => a) (fun _ => 0) 0 := by
  have he : centered 0 = diracProba 0 := Subtype.ext (gaussianReal_zero_var 0)
  rw [shapeLimit,he]
  apply tendsto_dirac_of_concentration
  intro U hU
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hU
  have ht := (tendsto_const_nhds (x := a)).div_atTop hu
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0),ht.eventually (gt_mem_nhds hε)]
    with i hi hi'
  symm
  apply measure_eq_zero_iff_ae_notMem.mpr
  let V := squarePosterior (u i) a (y i)
  have hg : ∀ᵐ z ∂V.map (scaled (u i*a) 0), z ∈ Metric.ball 0 ε := by
    refine (ae_map_iff (scaled_measurable (u i*a) 0).aemeasurable measurableSet_ball).mpr ?_
    filter_upwards [square_support hi ha (y i)] with z hz
    rw [Real.dist_eq,sub_zero,scaled,sub_zero,abs_of_pos (mul_pos (mul_pos hi ha) hz.1)]
    refine lt_of_le_of_lt ?_ hi'
    exact (mul_le_mul_of_nonneg_left hz.2.le (by positivity : 0 ≤ u i*a)).trans_eq (by field_simp)
  exact hg.mono fun _ hz => notMem_compl_iff.mpr (hB hz)

theorem tendsto_scaled {I : Type*} {l : Filter I} (u : I → ℝ) (y : I → ℝ)
    (hu : Tendsto u l atTop) (ha : 0 < a) :
    Tendsto (fun i => scaled (u i) 0 (inverseCDF (squarePosterior (u i) a (y i)) (1/2)))
      l (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero.comp hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
    rw [scaled,sub_zero]
    exact (mul_pos hi (inverseCDF_mem_Ioc_zero hi ha _ (by constructor <;> norm_num)).1).le
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
  rw [scaled,sub_zero]
  exact (mul_le_mul_of_nonneg_left
    (inverseCDF_mem_Ioc_zero hi ha _ (by constructor <;> norm_num)).2 hi.le).trans_eq (by
      change u i*(u i)⁻¹^2 = (u i)⁻¹
      field_simp)

theorem zero_notMem_region_squarePosterior {u δ : ℝ} (hu : 0 < u) (ha : a ∈ Ioo (0:ℝ) 1)
    (hδ : δ ∈ Ioo (0:ℝ) 1) (y : ℝ) :
    0 ∉ region (squarePosterior u a y) a
      (inverseCDF (squarePosterior u a y) (1/2)) (δ/2) (1-δ/2) := by
  have hx :=
      (inverseCDF_mem_Ioc_zero hu ha.1 y (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)).1
  have hz := (inverseCDF_mem_Ioc_zero hu ha.1 y (show δ/2 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith [hδ.1],by linarith [hδ.2]⟩)).1
  intro h
  have hh := h.1
  unfold corrected at hh
  linarith [mul_pos ha.1 hz,mul_pos (sub_pos.mpr ha.2) hx]

end NonparametricBayes.FractionalPosterior
