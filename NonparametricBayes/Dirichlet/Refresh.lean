/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletGibbs
public import Mathlib.Probability.Kernel.Invariance

/-! # Reversibility of a full conditional refresh
GV (2017), Theorem 5.3 and Algorithm 1, pp. 104–105.
A coordinate update preserves the weighted joint law, even when
the conditional was completed arbitrarily outside its support.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]

def refresh (G : Kernel Y X) : Kernel (Y × X) (Y × X) :=
  Kernel.deterministic Prod.fst measurable_fst ×ₖ G.comap Prod.fst measurable_fst

instance isMarkovKernel_refresh (G : Kernel Y X) [IsMarkovKernel G] :
    IsMarkovKernel (refresh G) := by unfold refresh;infer_instance

variable {J : Measure (Y × X)} [IsFiniteMeasure J] {G : Kernel Y X} [IsMarkovKernel G]

theorem refresh_flow_eq (h : J.fst ⊗ₘ G = J) {A B : Set (Y × X)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∫⁻ z in A, refresh G z B ∂J) =
      ∫⁻ y, G y (Prod.mk y ⁻¹' B) * G y (Prod.mk y ⁻¹' A) ∂J.fst := by
  rw [← lintegral_indicator ha]
  conv_lhs => rw [← h]
  rw [Measure.lintegral_compProd (((refresh G).measurable_coe hb).indicator ha)]
  refine lintegral_congr fun y => ?_
  have he : (fun x => A.indicator (fun z => refresh G z B) (y,x)) =
      (Prod.mk y ⁻¹' A).indicator (fun _ => G y (Prod.mk y ⁻¹' B)) := by
    funext x
    by_cases hx : (y,x) ∈ A
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ Prod.mk y ⁻¹' A from hx)]
      exact Kernel.deterministic_prod_apply' _ _ _ hb
    · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ Prod.mk y ⁻¹' A from hx)]
  rw [he,lintegral_indicator (measurable_prodMk_left ha),setLIntegral_const]

theorem refresh_reversible (h : J.fst ⊗ₘ G = J) : (refresh G).IsReversible J := by
  intro A B ha hb
  rw [refresh_flow_eq h ha hb,refresh_flow_eq h hb ha]
  exact lintegral_congr fun _ => mul_comm _ _

theorem refresh_invariant (h : J.fst ⊗ₘ G = J) : (refresh G).Invariant J :=
  (refresh_reversible h).invariant

end NonparametricBayes
