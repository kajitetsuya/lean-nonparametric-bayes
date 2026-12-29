/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.LocalProjection

/-! # Order-one splines on a measurable partition
GV (2017), pp. 233–234 and Appendix E.2, pp. 550–551.
The cells can have unequal masses. Both gaps and overlaps
on a null set are harmless.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace NonparametricBayes
variable {I X : Type*} [Fintype I] [MeasurableSpace X]
    {μ : Measure X} {S : I → Set X} {D : ℝ}

/-- The indicator function of the cell `S i`. -/
def cellBasis (S : I → Set X) (i : I) : X → ℝ := (S i).indicator (fun _ => 1)

def cellDual (μ : Measure X) (S : I → Set X) (i : I) (x : X) : ℝ :=
  (μ.real (S i))⁻¹ * cellBasis S i x

/-- The cells partition the space up to a null set, and their masses are within a factor `D` of `1
/ card I`. -/
def BalancedCells (μ : Measure X) (S : I → Set X) (D : ℝ) : Prop :=
  (∀ i, MeasurableSet (S i)) ∧ (∀ᵐ x ∂μ, ∃! i, x ∈ S i) ∧
    ∀ i, 0 < μ.real (S i) ∧ (μ.real (S i))⁻¹ ≤ D*Fintype.card I ∧
      μ.real (S i) ≤ D/Fintype.card I

theorem BalancedCells.unityBasis_cellBasis (h : BalancedCells μ S D) :
    UnityBasis μ (cellBasis S) := by
  refine ⟨fun i => measurable_const.indicator (h.1 i),?_⟩
  filter_upwards [h.2.1] with x hx
  obtain ⟨i,hi,hu⟩ := hx
  constructor
  · intro j
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact indicator_of_mem hi _
  intro j _ hj
  exact indicator_of_notMem (fun hx => hj (hu j hx)) _

theorem BalancedCells.integral (h : BalancedCells μ S D) (i : I) :
    (∫ x, |cellBasis S i x| ∂μ) = μ.real (S i) := by
  have he : ∀ x, |cellBasis S i x| = cellBasis S i x :=
    fun x => abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)
  simp_rw [he]
  exact integral_indicator_one (h.1 i)

theorem BalancedCells.dualBasis_cellBasis (h : BalancedCells μ S D) :
    DualBasis μ (cellBasis S) (cellDual μ S) := by
  intro i j
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have he (x : X) : cellDual μ S i x*cellBasis S i x =
        (μ.real (S i))⁻¹*|cellBasis S i x| := by
      by_cases hx : x ∈ S i <;> simp [cellDual,cellBasis,hx]
    simp_rw [he]
    rw [integral_const_mul,h.integral,inv_mul_cancel₀ (h.2.2 i).1.ne']
  rw [ite_eq_right hij]
  have hz : (fun x => cellDual μ S i x*cellBasis S j x) =ᵐ[μ] fun _ => (0:ℝ) := by
    filter_upwards [h.2.1] with x hx
    by_cases hi : x ∈ S i
    · have hj : x ∉ S j := fun hj => hij (hx.unique hi hj)
      simp [cellBasis,hj]
    simp [cellDual,cellBasis,hi]
  rw [integral_congr_ae hz,integral_zero]

theorem BalancedCells.localizedFamily_cellDual (h : BalancedCells μ S D) :
    LocalizedFamily μ (cellDual μ S) (D*Fintype.card I) 1 := by
  refine ⟨fun i => measurable_const.mul (h.unityBasis_cellBasis.1 i),?_,?_⟩
  · filter_upwards [h.2.1] with x hx
    obtain ⟨i,hi,hu⟩ := hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simpa [cellDual,cellBasis,hi,abs_of_nonneg (inv_nonneg.mpr (h.2.2 i).1.le)]
        using (h.2.2 i).2.1
    intro j _ hj
    have hn : x ∉ S j := fun hx => hj (hu j hx)
    simp [cellDual,cellBasis,hn]
  intro i
  simp only [cellDual,abs_mul,abs_of_nonneg (inv_nonneg.mpr (h.2.2 i).1.le)]
  rw [integral_const_mul,h.integral,inv_mul_cancel₀ (h.2.2 i).1.ne']

theorem BalancedCells.localFit_cellBasis {ε : ℝ} {f : X → ℝ} (h : BalancedCells μ S D) (he : 0 ≤ ε)
    (hf : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, |f y-f x| ≤ ε) :
    LocalFit μ (cellBasis S) (cellDual μ S) f ε := by
  apply h.unityBasis_cellBasis.localFit_of_oscillation he
  refine ae_of_all _ fun x i hi => ae_of_all _ fun y hy => hf i x ?_ y ?_
  · by_contra hx
    exact hi (indicator_of_notMem hx _)
  by_contra hx
  exact hy (by simp [cellDual,cellBasis,hx])

end NonparametricBayes
