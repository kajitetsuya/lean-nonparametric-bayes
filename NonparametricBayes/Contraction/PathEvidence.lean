/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.LogLaw
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-! # Almost sure lower bounds by integrating eventual pointwise witnesses
GV (2017), pp. 138–140. A positive prior set of good laws is essential.
No assumption uniform in the time of entry into the good event is needed. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- If each parameter in a positive prior witness eventually gives enough
weight, then almost surely the integrated evidence eventually exceeds every
strictly smaller mass times that same threshold. The threshold may vary. -/
theorem ae_eventually_le_evidence {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
    {π : Measure Θ} [IsFiniteMeasure π] {μ : Measure Ω} [SFinite μ]
    {W : Set Θ} {d : ℝ≥0∞} (hd : d < π W)
    {w : ℕ → Ω → Θ → ℝ≥0∞} (hw : ∀ n, Measurable (Function.uncurry (w n)))
    (c : ℕ → ℝ≥0∞)
    (h : ∀ᵐ θ ∂π.restrict W, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, c n ≤ w n ω θ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, c n * d ≤ ∫⁻ θ, w n ω θ ∂π := by
  classical
  have he : MeasurableSet {x : Ω × Θ | ∀ᶠ n in atTop, c n ≤ w n x.1 x.2} := by
    let s := fun n => {x : Ω × Θ | c n ≤ w n x.1 x.2}
    have hs : ∀ n, MeasurableSet (s n) := fun n => measurableSet_le measurable_const (hw n)
    have hset : {x : Ω × Θ | ∀ᶠ n in atTop, c n ≤ w n x.1 x.2} = liminf s atTop := by
      ext x
      rw [mem_liminf_iff_eventually_mem]
      rfl
    rw [hset]
    exact MeasurableSet.measurableSet_liminf hs
  have hu : ∀ᵐ ω ∂μ, ∀ᵐ θ ∂π.restrict W, ∀ᶠ n in atTop, c n ≤ w n ω θ :=
    (Measure.ae_ae_comm (p := fun ω θ => ∀ᶠ n in atTop, c n ≤ w n ω θ) he).mpr h
  filter_upwards [hu] with ω hω
  let G := fun n => {θ | c n ≤ w n ω θ}
  have hm (n) : Measurable (w n ω) := (hw n).comp (measurable_const.prodMk measurable_id)
  have hG (n) : MeasurableSet (G n) := measurableSet_le measurable_const (hm n)
  have ht : Tendsto (fun n => π.restrict W (G n)) atTop (𝓝 (π W)) := by
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := π.restrict W)
      (F := fun n => (G n).indicator (1 : Θ → ℝ≥0∞)) (f := fun _ => 1) (fun _ => 1)
      (fun n => measurable_const.indicator (hG n))
      (fun n => .of_forall fun θ => by by_cases hx : θ ∈ G n <;> simp [hx])
      (by simp) (by
        filter_upwards [hω] with θ hθ
        exact tendsto_const_nhds.congr' (hθ.mono fun n hn =>
          (indicator_of_mem (show θ ∈ G n from hn) (1 : Θ → ℝ≥0∞)).symm))
    simpa only [lintegral_indicator_one (hG _), lintegral_const, one_mul,
      Measure.restrict_apply_univ] using hlim
  filter_upwards [ht.eventually (lt_mem_nhds hd)] with n hn
  exact (mul_le_mul' le_rfl (le_trans (le_of_lt hn) (Measure.restrict_le_self (s := W) (G n)))).trans
    (mul_meas_ge_le_lintegral (hm n) (c n))

end NonparametricBayes
