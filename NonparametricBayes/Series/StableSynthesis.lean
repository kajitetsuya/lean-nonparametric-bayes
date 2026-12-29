/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CenteredSeries
public import NonparametricBayes.Series.TiltGeometry

/-! # Normalization of stable bases
GV (2017), Lemma E.6, pp. 552–553, and Lemma 9.3, p. 235.
A two-sided synthesis estimate on the whole Euclidean space
descends to an estimate modulo constants on the centered space.
-/
@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace NonparametricBayes
variable {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X}
    {B : I → X → ℝ} {D : ℝ}

/-- The basis functions are nonnegative and add up to one almost everywhere. -/
def UnityBasis (μ : Measure X) (B : I → X → ℝ) : Prop :=
  (∀ i, Measurable (B i)) ∧ ∀ᵐ x ∂μ, (∀ i, 0 ≤ B i x) ∧ ∑ i, B i x = 1

/-- The energy of a series is within a factor `D` of the average squared coefficient. -/
def StableBasis (μ : Measure X) (B : I → X → ℝ) (D : ℝ) : Prop :=
  ∀ u : I → ℝ,
    squareEnergy μ (basisSeries B u) ≤ ENNReal.ofReal (D*((∑ i, (u i)^2)/Fintype.card I)) ∧
    ENNReal.ofReal ((∑ i, (u i)^2)/Fintype.card I) ≤
      ENNReal.ofReal D * squareEnergy μ (basisSeries B u)

theorem UnityBasis.ae_abs_centeredSeries_le (h : UnityBasis μ B) {u : centeredSpace I} {M : ℝ}
    (hu : u ∈ seriesBox I M) : ∀ᵐ x ∂μ, |centeredSeries B u x| ≤ M :=
  h.2.mono fun _ hx => basisSeries_abs_le hx.1 hx.2 hu

theorem UnityBasis.exists_ae_abs_centeredSeries_le (h : UnityBasis μ B) (u : centeredSpace I) :
    ∃ M : ℝ, ∀ᵐ x ∂μ, |centeredSeries B u x| ≤ M := by
  refine ⟨∑ i, |u.val i|,h.ae_abs_centeredSeries_le ?_⟩
  intro i
  exact Finset.single_le_sum (f := fun j => |u.val j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

theorem UnityBasis.measurable [MeasurableSpace (centeredSpace I)]
    [OpensMeasurableSpace (centeredSpace I)] (h : UnityBasis μ B) :
    Measurable (Function.uncurry (centeredSeries B)) := by
  exact Finset.measurable_sum _ fun i _ =>
    ((continuous_centered_coordinate i).measurable.comp measurable_fst).mul
      ((h.1 i).comp measurable_snd)

theorem UnityBasis.shift_energy_eq (h : UnityBasis μ B) (u v : centeredSpace I) (c : ℝ) :
    squareEnergy μ (fun x => centeredSeries B u x-centeredSeries B v x-c) =
      squareEnergy μ (basisSeries B (fun i => u.val i-v.val i-c)) := by
  refine lintegral_congr_ae ?_
  filter_upwards [h.2] with x hx
  simp only [centeredSeries,basisSeries_sub_const hx.2]

theorem StableBasis.stableLogFamily_centeredSeries (h : StableBasis μ B D) (hb : UnityBasis μ B)
    (S : Set (centeredSpace I)) :
    StableLogFamily μ (centeredSeries B) S D (√(Fintype.card I : ℝ)) := by
  intro u _ v _
  rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]
  constructor
  · have he := hb.shift_energy_eq u v 0
    simp only [sub_zero] at he
    rw [he,centered_dist_sq]
    exact (h _).1
  intro c
  rw [hb.shift_energy_eq]
  exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (centered_dist_shift_le u v c)
    (Nat.cast_nonneg _))).trans (h _).2

end NonparametricBayes
