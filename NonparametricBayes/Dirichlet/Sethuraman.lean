/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.StreamFixed
public import NonparametricBayes.Dirichlet.FixedCharacterization

/-! # Constructing the Dirichlet process by stick breaking
GV (2017), Theorem 4.12, p. 72. Use the normalized-gamma representation
of the breaks. There is no topology on the base space. The law on
countably additive probabilities is constructed directly on an iid stream.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {H α : Measure X}
    [IsProbabilityMeasure H] [IsFiniteMeasure α]

/-- Take the new share of a gamma pair. -/
def gammaBreak (z : ℝ × ℝ × X) : ℝ := z.2.1 / (z.1 + z.2.1)

theorem measurable_gammaBreak : Measurable (gammaBreak (X := X)) := by
  unfold gammaBreak
  fun_prop

omit [IsProbabilityMeasure H] in
/-- A positive fraction strictly below one, with the old share equal to
the remainder. -/
theorem gammaBreak_support {m b : ℝ≥0} (hm : 0 < m) (hb : 0 < b) :
    ∀ᵐ z ∂gammaInnovation H m b, gammaBreak z ∈ Ioo 0 1 ∧
      z.1 / (z.1 + z.2.1) = 1 - gammaBreak z := by
  filter_upwards [gammaInnovation_pos (H := H) hm hb] with z hz
  have hp := add_pos hz.1 hz.2
  unfold gammaBreak
  refine ⟨⟨div_pos hz.2 hp, (div_lt_one hp).mpr (lt_add_of_pos_left _ hz.1)⟩, ?_⟩
  rw [eq_sub_iff_add_eq, ← add_div, div_self hp.ne']

/-- The distribution obtained by sampling atoms from H and independent
gamma pairs of shapes m and one at each step. -/
def gammaStickLaw (H : Measure X) [IsProbabilityMeasure H] (m : ℝ≥0) :
    Measure (ProbabilityMeasure X) :=
  (Measure.infinitePi (fun _ : ℕ => gammaInnovation H m 1)).map
    (streamDraw gammaBreak (fun z => z.2.2))

instance (m : ℝ≥0) : IsProbabilityMeasure (gammaStickLaw H m) :=
  ⟨by rw [gammaStickLaw, Measure.map_apply (measurable_streamDraw measurable_gammaBreak
    measurable_snd.snd) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The normalized-gamma stick construction has all the Dirichlet
partition laws, including those with zero cells. -/
theorem isDirichletProcess_gammaStickLaw (hα : α univ ≠ 0)
    (hH : H = (α univ)⁻¹ • α) :
    IsDirichletProcess α (gammaStickLaw H (α univ).toNNReal) := by
  have hm := ENNReal.toNNReal_pos hα (measure_ne_top _ _)
  have hv := gammaBreak_support (H := H) hm (show (0 : ℝ≥0) < 1 from zero_lt_one)
  apply isDirichletProcess_of_gammaFixed hα hH
  exact isAtomicFixed_map_streamDraw measurable_gammaBreak measurable_snd.snd
    (hv.mono (fun _ hz => ⟨hz.1.1, hz.1.2.le⟩)) (by fun_prop) (hv.mono fun _ hz => hz.2)

/-- Existence and uniqueness on every measurable space for every nonzero
finite base. The target space consists of countably additive probabilities. -/
theorem existsUnique_dirichletProcess (α : Measure X) [IsFiniteMeasure α] (hα : α univ ≠ 0) :
    ∃! D : ProbabilityMeasure (ProbabilityMeasure X), IsDirichletProcess α (D : Measure _) := by
  let H := (α univ)⁻¹ • α
  have hp : IsProbabilityMeasure H :=
    ⟨by unfold H; rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hα (measure_ne_top _ _)]⟩
  have hd := isDirichletProcess_gammaStickLaw (H := H) hα rfl
  exact ⟨⟨gammaStickLaw H (α univ).toNNReal, inferInstance⟩, hd, fun _ h => Subtype.ext (h.unique hd)⟩

end NonparametricBayes
