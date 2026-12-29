/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.InverseCDF

/-! # Geometry of a one-coordinate prior
Rousseau and Szabó, arXiv:1609.05067v4, Assumptions A1, A3, and A4, PDF pp. 8–9. Uniform segments can be embedded in models of any positive ambient dimension. Scaling the distance changes the small-ball probabilities.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

variable {s r δ : ℝ}

theorem measure_openUniform_Icc_le_ofReal_sub (a b : ℝ) :
    openUniform (Icc a b) ≤ ENNReal.ofReal (b-a) :=
  (Measure.restrict_le_self (μ := volume) (s := Ioo (0:ℝ) 1) (Icc a b)).trans_eq Real.volume_Icc

theorem measure_openUniform_Iic_eq {a : ℝ} (ha : a ≤ 1) :
    openUniform (Iic a) = ENNReal.ofReal a := by
  have hl : Ioo (0:ℝ) a ⊆ Iic a ∩ Ioo (0:ℝ) 1 :=
    fun x hx => ⟨hx.2.le,hx.1,hx.2.trans_le ha⟩
  have hu : Iic a ∩ Ioo (0:ℝ) 1 ⊆ Ioc (0:ℝ) a := fun _ hx => ⟨hx.2.1,hx.1⟩
  rw [openUniform,Measure.restrict_apply measurableSet_Iic]
  exact le_antisymm ((measure_mono hu).trans_eq (by rw [Real.volume_Ioc,sub_zero]))
    ((by rw [Real.volume_Ioo,sub_zero] : volume (Ioo (0:ℝ) a) = _).symm.trans_le (measure_mono hl))

theorem measure_openUniform_Ioi_eq {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    openUniform (Ioi (1-a)) = ENNReal.ofReal a := by
  rw [openUniform,Measure.restrict_apply measurableSet_Ioi,
    show Ioi (1-a) ∩ Ioo (0:ℝ) 1 = Ioo (1-a) 1 from
      Set.Subset.antisymm (fun _ h => ⟨h.1,h.2.2⟩)
        (fun _ h => ⟨h.1,(sub_nonneg.mpr ha.2).trans_lt h.1,h.2⟩),
    Real.volume_Ioo,sub_sub_cancel]

theorem scaled_le (hs : 0 < s) (x : ℝ) (r : ℝ) :
    openUniform {y | |s*y-x| ≤ r} ≤ ENNReal.ofReal (2*r/s) := by
  have h : {y | |s*y-x| ≤ r} ⊆ Icc ((x-r)/s) ((x+r)/s) := by
    intro y hy
    change |s*y-x| ≤ r at hy
    obtain ⟨hl,hu⟩ := abs_le.mp hy
    rw [mem_Icc,div_le_iff₀' hs,le_div_iff₀' hs]
    constructor <;> linarith
  refine (measure_mono h).trans ((measure_openUniform_Icc_le_ofReal_sub _ _).trans_eq ?_)
  congr 1
  ring

theorem scaled_start_eq (hs : 0 < s) (hr : r ≤ s) :
    openUniform {y | s*y ≤ r} = ENNReal.ofReal (r/s) := by
  rw [show {y | s*y ≤ r} = Iic (r/s) from Set.ext (fun y => (le_div_iff₀' hs).symm)]
  exact measure_openUniform_Iic_eq ((div_le_one hs).mpr hr)

theorem scaled_ratio_le (hs : 0 < s) (hr : r ≤ s) (hδ : 0 ≤ δ)
    (x : ℝ) {E : Set ℝ} (he : E ⊆ {y | |s*y-x| ≤ δ*r}) :
    openUniform E ≤ ENNReal.ofReal (2*δ) * openUniform {y | s*y ≤ r} := by
  refine (measure_mono he).trans ((scaled_le hs _ _).trans_eq ?_)
  rw [scaled_start_eq hs hr,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end NonparametricBayes.SieveCoverage
