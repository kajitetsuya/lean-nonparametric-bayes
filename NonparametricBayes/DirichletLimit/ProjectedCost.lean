/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RestrictedTransfer
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Measurable costs of finite-coordinate approximations
GV (2017), Theorem 12.2, pp. 364–365, The supremum over all bounded Lipschitz tests is lower semicontinuous in a finite evaluation matrix.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

open BridgeLimit
attribute [local instance] isProbabilityMeasure_exponentials
variable {I : Type*} {m n : ℕ}

def coordinates (a : Fin n → Fin m → ℝ) (y : Fin n → ℝ) (j : Fin m) :=
  √(n:ℝ)*((∑ i, (y i / ∑ k, y k)*a i j)-(n:ℝ)⁻¹*∑ i, a i j)

def projected (ι : I → Fin m) (a : Fin n → Fin m → ℝ) (y : Fin n → ℝ) :=
  coordinates a y ∘ ι

def fee (ι : I → Fin m) (a : Fin n → Fin m → ℝ) (target : ((I → ℝ) → ℝ) → ℝ) :=
  ⨆ φ : {φ // LipschitzTest (I := I) φ}, ENNReal.ofReal
    |(∫ y, φ.val (projected ι a y) ∂exponentials n) - target φ.val|

theorem replicate_continuous (ι : I → Fin m) {φ : (I → ℝ) → ℝ} (h : LipschitzTest φ) :
    Continuous (fun v : Fin m → ℝ => φ (v ∘ ι)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => ?_)).continuous
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
  exact h.2 _ _ _ (norm_nonneg _) fun i =>
    (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x-y) (ι i))

theorem projected_measurable {Ω : Type*} [MeasurableSpace Ω]
    {a : Ω → Fin n → Fin m → ℝ} {y : Ω → Fin n → ℝ} (ha : Measurable a) (hy : Measurable y)
    (ι : I → Fin m) {φ : (I → ℝ) → ℝ} (h : LipschitzTest φ) :
    Measurable fun ω => φ (projected ι (a ω) (y ω)) := by
  refine (replicate_continuous ι h).measurable.comp
    (show Measurable (fun ω => coordinates (a ω) (y ω)) from ?_)
  unfold coordinates
  fun_prop

theorem projected_integrable (ι : I → Fin m) (a : Fin n → Fin m → ℝ)
    {φ : (I → ℝ) → ℝ} (h : LipschitzTest φ) :
    Integrable (fun y => φ (projected ι a y)) (exponentials n) :=
  Integrable.of_bound (projected_measurable measurable_const measurable_id ι h).aestronglyMeasurable
    1 (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (h.1 _))

theorem projected_continuous (ι : I → Fin m)
    {φ : (I → ℝ) → ℝ} (h : LipschitzTest φ) (n : ℕ) :
    Continuous (fun a : Fin n → Fin m → ℝ => ∫ y, φ (projected ι a y) ∂exponentials n) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (.of_forall fun b => (projected_integrable ι b h).aestronglyMeasurable)
    (.of_forall fun _ => ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (h.1 _))
    (integrable_const 1) ?_
  filter_upwards with y
  have hc : Continuous (fun a : Fin n → Fin m → ℝ => coordinates a y) := by
    unfold coordinates
    fun_prop
  exact ((replicate_continuous ι h).comp hc).tendsto a

theorem fee_measurable (ι : I → Fin m) (target : ((I → ℝ) → ℝ) → ℝ) (n : ℕ) :
    Measurable fun a : Fin n → Fin m → ℝ => fee ι a target := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iSup fun φ =>
    (ENNReal.continuous_ofReal.comp
      ((projected_continuous ι φ.property n).sub continuous_const).abs).lowerSemicontinuous

theorem fee_le (ι : I → Fin m) (a : Fin n → Fin m → ℝ)
    (target : ((I → ℝ) → ℝ) → ℝ) {φ : (I → ℝ) → ℝ} (h : LipschitzTest φ) :
    ENNReal.ofReal |(∫ y, φ (projected ι a y) ∂exponentials n) - target φ| ≤ fee ι a target :=
  le_iSup_of_le ⟨φ,h⟩ le_rfl

end NonparametricBayes.OuterTest
