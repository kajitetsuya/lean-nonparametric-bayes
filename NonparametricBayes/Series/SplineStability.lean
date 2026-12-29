/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SplineSupport

/-! # Uniform stability of clamped splines
GV (2017), Lemma E.6, pp. 552–553. For each degree a
single pair of constants works on every uniform grid.
The sup norm bounds are stated using essential bounds.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {r : ℕ} {C : ℝ} {g : (Fin r → Fin (2*r+1)) → ℝ → ℝ}

def splineConstant (r : ℕ) (C : ℝ) : ℝ := (r+1:ℝ)^2+(r+1:ℝ)*C^2

theorem splineConstant_pos (r : ℕ) (C : ℝ) : 0 < splineConstant r C := by
  unfold splineConstant
  positivity

theorem add_one_mul_le_splineConstant (K r : ℕ) (C : ℝ) :
    (r+1:ℝ)*(K*C)*C ≤ splineConstant r C*Fintype.card (Fin (K+r)) := by
  rw [Fintype.card_fin,Nat.cast_add]
  calc
    _ = (r+1:ℝ)*C^2*K := by ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (sq_nonneg _))
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.cast_nonneg _) (splineConstant_pos _ _).le

theorem integral_unitBase_le_splineConstant {K : ℕ} [NeZero K] (i : Fin (K+r)) (C : ℝ) :
    (∫ x, |splineBasis K r i x| ∂unitBase) ≤ splineConstant r C/Fintype.card (Fin (K+r)) :=
  (integral_unitBase_le i).trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _))

theorem IsCellDualTable.stableBasis_unitBase (h : IsCellDualTable r g C) (hc : 1 ≤ C)
    (K : ℕ) [NeZero K] : StableBasis unitBase (splineBasis K r) (splineConstant r C) := by
  have hμ := isProbabilityMeasure_unitBase
  have hp := zero_lt_one.trans_le hc
  exact (h.dualBasis_unitBase K).stableBasis_stable (unityBasis_unitBase K r)
      (h.localizedFamily_unitBase hp.le K)
    (by positivity) (splineConstant_pos r C) (add_one_mul_le_splineConstant K r C)
    (fun i => integral_unitBase_le_splineConstant i C)

theorem exists_spline_stability (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℕ, ∀ [NeZero K],
      StableBasis unitBase (splineBasis K r) (splineConstant r C) ∧
      ∀ (u : Fin (K+r) → ℝ) (M : ℝ), 0 ≤ M →
        ((∀ i, |u i| ≤ M) → ∀ᵐ x ∂unitBase, |basisSeries (splineBasis K r) u x| ≤ M) ∧
        ((∀ᵐ x ∂unitBase, |basisSeries (splineBasis K r) u x| ≤ M) → ∀ i, |u i| ≤ C*M) := by
  obtain ⟨C,g,hc,h⟩ := exists_cellDualTable r
  have hμ := isProbabilityMeasure_unitBase
  refine ⟨C,hc,?_⟩
  intro K hK
  have hb := unityBasis_unitBase K r
  refine ⟨h.stableBasis_unitBase hc K,?_⟩
  intro u M hm
  exact ⟨fun hu => hb.2.mono fun _ hx => basisSeries_abs_le hx.1 hx.2 hu,
    fun hu => (h.dualBasis_unitBase K).inverse_le hb
      (h.localizedFamily_unitBase (zero_le_one.trans hc) K) hm hu⟩

end NonparametricBayes
