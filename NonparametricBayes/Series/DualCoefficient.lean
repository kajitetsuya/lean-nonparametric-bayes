/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.DualEnergy

/-! # Uniform coefficient control
GV (2017), Lemmas 9.2 and 9.6, pp. 235–236, and E.6, pp. 552–553.
The inverse constant is a bound for the L¹ norms of the dual
functions. The small-log condition uses this same constant.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes
variable {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X}
    {B G : I → X → ℝ} {H T L M ε : ℝ} {f : X → ℝ}

def dualCoefficient (μ : Measure X) (G : I → X → ℝ) (f : X → ℝ) (i : I) : ℝ :=
  ∫ x, G i x*f x ∂μ

variable [IsFiniteMeasure μ]

theorem LocalizedFamily.abs_dualCoefficient_le (hg : LocalizedFamily μ G H T) (i : I) (hl : 0 ≤ L)
    (hi : Integrable (fun x => G i x*f x) μ)
    (hf : ∀ᵐ x ∂μ, G i x ≠ 0 → |f x| ≤ L) :
    |dualCoefficient μ G f i| ≤ T*L := by
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hi.abs
    ((hg.integrable i).abs.mul_const L) ?_).trans ?_)
  · filter_upwards [hf] with x hx
    rw [abs_mul]
    by_cases he : G i x = 0
    · simp [he]
    exact mul_le_mul_of_nonneg_left (hx he) (abs_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hg.2.2 i) hl

theorem DualBasis.inverse_le (hd : DualBasis μ B G) (hb : UnityBasis μ B)
    (hg : LocalizedFamily μ G H T) {u : I → ℝ} (hl : 0 ≤ L)
    (hu : ∀ᵐ x ∂μ, |basisSeries B u x| ≤ L) (i : I) : |u i| ≤ T*L := by
  obtain ⟨hi,he⟩ := hd.integrable_basisSeries_and_integral_basisSeries_eq hb hg u i
  rw [← he]
  exact hg.abs_dualCoefficient_le i hl hi (hu.mono fun _ hx _ => hx)

theorem DualBasis.half_box_le (hd : DualBasis μ B G) (hb : UnityBasis μ B)
    (hg : LocalizedFamily μ G H T) {u : I → ℝ} (hl : 0 ≤ L) (he : 0 ≤ ε)
    (hf : ∀ᵐ x ∂μ, |f x| ≤ L) (hu : ∀ᵐ x ∂μ, |f x-basisSeries B u x| ≤ ε)
    (hm : T*L ≤ M/4) (ht : T*ε ≤ M/4) (i : I) :
    |u i| ≤ M/2 := by
  have h : ∀ᵐ x ∂μ, |basisSeries B u x| ≤ L+ε := by
    filter_upwards [hf,hu] with x hx hy
    calc
      _ = |f x-(f x-basisSeries B u x)| := by rw [sub_sub_cancel]
      _ ≤ L+ε := (abs_sub _ _).trans (add_le_add hx hy)
  exact (hd.inverse_le hb hg (add_nonneg hl he) h i).trans (by linarith)

end NonparametricBayes
