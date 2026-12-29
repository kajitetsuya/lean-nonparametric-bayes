/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.VanishingVariance
public import NonparametricBayes.Semiparametric.FractionalLaplace

/-! # Zero variance defeats corrected coverage
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF p. 20. A constant likelihood, independent sampling, and shrinking absolutely continuous priors. Both the centering statistic and the recentering estimator are identically zero.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

theorem uninformative_eq (P : Measure ℝ) [IsProbabilityMeasure P] (α : ℝ) :
    posterior P (fun _ => 1) α P = P := by
  have he : weight (fun _ : ℝ => 1) α = fun _ => 1 := by
    funext x
    simp [weight,powerWeight]
  rw [posterior,he]
  ext s hs
  rw [weightedUpdate_apply (by simp) hs]
  simp

theorem law_eq_centered (P : Measure ℝ) [IsProbabilityMeasure P] (s : ℝ) :
    law P ((scaled_measurable s 0).comp (measurable_const (a := (0:ℝ)))) = centered 0 := by
  apply Subtype.ext
  change P.map (scaled s 0 ∘ fun _ => 0) = gaussianReal 0 0
  simp [scaled,Function.comp_def,gaussianReal_zero_var]

theorem zero_notMem_region_narrow {a p d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hp : p ∈ Ioo (0:ℝ) 1) (q : ℝ) : 0 ∉ region (narrow d) a 0 p q := by
  have hx := mul_pos ha (inverseCDF_pos hd hp)
  intro hh
  have hh' := hh.1
  simp only [corrected,sub_zero,zero_add] at hh'
  exact hx.not_ge hh'.le

theorem zero_boundary {a δ : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hδ : δ ∈ Ioo (0:ℝ) 1) :
    let d := fun n : ℕ => (n:ℝ)⁻¹
    let s := fun n : ℕ => √(n:ℝ)
    shapeLimit atTop (fun n => narrow (d n)) s (fun _ => a) (fun _ => 0) 0 ∧
    (∀ n, 0 < n → narrow (d n) ≪ volume) ∧
    (∀ n, 0 < n → 0 ∉ region (narrow (d n)) a 0 (δ/2) (1-δ/2)) := by
  intro d s
  have hd (n : ℕ) (hn : 0 < n) : 0 < d n := by unfold d;positivity
  refine ⟨shapeLimit_narrow ((eventually_gt_atTop 0).mono hd) ?_ ?_,fun n hn =>
    absolutelyContinuous_narrow (hd n hn),fun n hn => zero_notMem_region_narrow ha.1 (hd n hn)
      ⟨by linarith [hδ.1],by linarith [hδ.2]⟩ _⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (by unfold s;positivity) ha.1
  have ht := (tendsto_inv_atTop_zero.comp
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const a
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (√(n:ℝ))⁻¹*a = √(n:ℝ)*a*(n:ℝ)⁻¹
  have he : 0 < (n:ℝ) := by positivity
  field_simp
  rw [sq_sqrt he.le,mul_comm]

end NonparametricBayes.FractionalPosterior
