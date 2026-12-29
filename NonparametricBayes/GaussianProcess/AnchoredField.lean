/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.LogGaussian
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! # The anchored image of a Banach-valued process
GV (2017), Theorem 11.21, pp. 321–322. Subtract the value at
a fixed point. The transformed path need not belong to the old
Banach space. Its closed image in bounded functions suffices.
-/
@[expose] public section
noncomputable section
open Set Metric TopologicalSpace
open scoped ENNReal
namespace NonparametricBayes

variable {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def IsAnchor (F : E → X → ℝ) (a : X) (T : E →L[ℝ] V) :=
  ∀ (w y : E) (d : ℝ), dist (T w) (T y) ≤ d ↔
    ∀ x, |(F w x - F y x) - (F w a - F y a)| ≤ d

variable (L : X → StrongDual ℝ E) (hl : ∀ x, ‖L x‖ ≤ 1) (a : X)
include hl in
theorem anchor_direction_le (w : E) (x : X) :
    ‖L x w - L a w‖ ≤ 2*‖w‖ := by
  have h (i) := ((L i).le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg w) (hl i))
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h x) (h a))

def anchorSequence (L : X → StrongDual ℝ E) (hl : ∀ x, ‖L x‖ ≤ 1) (a : X) (w : E) : lp (fun _ : X => ℝ) ∞ :=
  ⟨fun x => L x w - L a w,memℓp_infty ⟨2*‖w‖,forall_mem_range.mpr
    (anchor_direction_le L hl a w)⟩⟩

def anchorOperator : E →L[ℝ] lp (fun _ : X => ℝ) ∞ :=
  LinearMap.mkContinuous
    ({ toFun := anchorSequence L hl a
       map_add' := by
         intro w y
         apply lp.ext
         funext x
         change L x (w+y)-L a (w+y) = L x w-L a w+(L x y-L a y)
         rw [map_add,map_add];ring
       map_smul' := by
         intro c w
         apply lp.ext
         funext x
         change L x (c • w)-L a (c • w) = c • (L x w-L a w)
         rw [map_smul,map_smul,smul_sub] } : E →ₗ[ℝ] lp (fun _ : X => ℝ) ∞)
    2 (fun w => lp.norm_le_of_forall_le (by positivity) (anchor_direction_le L hl a w))

abbrev anchorSpace :=
  (LinearMap.range (anchorOperator L hl a).toLinearMap).topologicalClosure

def anchorMap : E →L[ℝ] ↥(anchorSpace L hl a) :=
  (anchorOperator L hl a).codRestrict (anchorSpace L hl a)
    (fun w => subset_closure (show anchorOperator L hl a w ∈ range (anchorOperator L hl a)
      from mem_range_self w))

theorem secondCountableTopology_subtype_mem_anchorSpace [SecondCountableTopology E] :
    SecondCountableTopology ↥(anchorSpace L hl a) := by
  have : SeparableSpace ↥(anchorSpace L hl a) :=
    (isSeparable_range (anchorOperator L hl a).continuous).closure.separableSpace
  infer_instance

theorem anchorMap_isAnchor :
    IsAnchor (fun w x => L x w) a (anchorMap L hl a) := by
  intro w y d
  rw [dist_eq_norm,← map_sub]
  change ‖anchorSequence L hl a (w-y)‖ ≤ d ↔ _
  have he (x) : ‖anchorSequence L hl a (w-y) x‖ =
      |(L x w-L x y)-(L a w-L a y)| := by
    change ‖L x (w-y)-L a (w-y)‖ = _
    rw [map_sub,map_sub,Real.norm_eq_abs]
  constructor
  · intro h x
    rw [← he]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ x).trans h
  intro h
  have : Nonempty X := ⟨a⟩
  exact lp.norm_le_of_forall_le' d (fun x => (he x).trans_le (h x))

end NonparametricBayes
