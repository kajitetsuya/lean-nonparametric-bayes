/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.BandCosts

/-! # Local-band error decomposition
GV (2017), Theorems 8.19 and 8.23, pp. 207–209. The same shell
budget controls both mean risk and risk above a chosen posterior
threshold on the event where the evidence is adequate.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    {W S : Set Θ} {d : Θ → ℝ} {r v c : ℝ} {J m : ℕ}

/-- The bound permits an auxiliary sampling measure dominated by P.
In particular we may restrict to the good-evidence event. -/
theorem IsPosterior.lintegral_le_layerSeries (hR : IsPosterior π K R)
    (hs : MeasurableSet S) (hd : Measurable d) (hw : π W ≠ 0)
    (h : BandCosts P K π W S d r v c J) (hr : 0 < r) (hm : J ≤ m) (hm' : 0 < m)
    (ht : 0 < layerScale c v m) (hv : v ≤ layerScale c v m)
    {ν : Measure X} (hν : ν ≤ P)
    {Z : X → ℝ≥0∞} (hz : Measurable Z) (hl : ν.withDensity Z ≤ K ∘ₘ π) :
    let t := layerScale c v m
    let z := layerDecay (t+t) * π W
    (∫⁻ x, R x {θ | θ ∈ S ∧ (m:ℝ)*r < d θ} ∂ν) ≤
      layerSeries t + ν {x | Z x < z} + layerSeries t := by
  intro t z
  choose α β ht' hsize hmiss using h.exists_layers hr hm ht hv
  let U := shell S d (m*r)
  have hU (k) : MeasurableSet (U k) := hs.inter
    ((measurableSet_lt measurable_const hd).inter (measurableSet_le hd measurable_const))
  have hA : MeasurableSet {θ | θ ∈ S ∧ (m:ℝ)*r < d θ} :=
    hs.inter (measurableSet_lt measurable_const hd)
  have hu : {θ | θ ∈ S ∧ (m:ℝ)*r < d θ} ⊆ ∅ ∪ ⋃ k, U k := by
    intro θ hθ
    obtain ⟨k,hk,_⟩ := shell_exists (S := S) (d := d) (θ := θ)
      (show 0 < (m:ℝ)*r by positivity) hθ.1 (j := 1) le_rfl (by simpa using hθ.2)
    exact Or.inr (mem_iUnion.mpr ⟨k,hk⟩)
  have hz0 : z ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hw
  have hzt : z ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have htest (k) : Testable ν K (U k) (α k) (β k) := by
    obtain ⟨φ,hφ,hb,ha,hm₁⟩ := ht' k
    exact ⟨φ,hφ,hb,(lintegral_mono' hν le_rfl).trans ha,hm₁⟩
  have hh := hR.risk_geometric_le hA MeasurableSet.empty hz hl hz0 hzt
    U hU hu htest hsize hmiss
  rw [measure_empty,mul_zero,zero_add,one_mul] at hh
  exact hh

theorem IsPosterior.band_tail_le (hR : IsPosterior π K R)
    (hs : MeasurableSet S) (hd : Measurable d) (hw : π W ≠ 0)
    (h : BandCosts P K π W S d r v c J) (hr : 0 < r) (hm : J ≤ m) (hm' : 0 < m)
    (ht : 0 < layerScale c v m) (hv : v ≤ layerScale c v m)
    {Z : X → ℝ≥0∞} (hz : Measurable Z) (hl : P.withDensity Z ≤ K ∘ₘ π)
    {u : ℝ≥0∞} (hu : u ≠ 0) (hu' : u ≠ ∞) :
    let t := layerScale c v m
    let z := layerDecay (t+t) * π W
    P {x | u ≤ R x {θ | θ ∈ S ∧ (m:ℝ)*r < d θ}} ≤
      P {x | Z x < z} + (layerSeries t + layerSeries t)/u := by
  intro t z
  have hA : MeasurableSet {θ | θ ∈ S ∧ (m:ℝ)*r < d θ} :=
    hs.inter (measurableSet_lt measurable_const hd)
  refine tail_on_good_le (R.measurable_coe hA) hu hu' ?_
  rw [ENNReal.mul_div_cancel hu hu']
  have he := hR.lintegral_le_layerSeries hs hd hw h hr hm hm' ht hv Measure.restrict_le_self
    hz (le_restrict_density hl {x | z ≤ Z x})
  have hh : {x | Z x < z} ∩ {x | z ≤ Z x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => (show Z x < z from hx.1).not_ge hx.2
  change _ ≤ layerSeries t + P.restrict {x | z ≤ Z x} {x | Z x < z} + layerSeries t at he
  rwa [Measure.restrict_apply (measurableSet_lt hz measurable_const),hh,measure_empty,add_zero] at he

end NonparametricBayes
