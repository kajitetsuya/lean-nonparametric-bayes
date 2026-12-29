/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.WeightedLaws

/-! # Stability of conditional comparisons under translation
Castillo (2017), Theorem 3, pp. 2080–2081. Control of the
shift on the data event suffices. Outside the weighted-null
space the arbitrary test values need no regularity.
-/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NonparametricBayes

variable {I V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    {Q : Measure V} {R : Measure W} {w g : I → ℝ} {Y : V → I → ℝ}

theorem WeightedNull.add {x y : I → ℝ} (hx : WeightedNull w x) (hy : WeightedNull w y) :
    WeightedNull w (x+y) := by
  unfold WeightedNull at *
  simpa only [Pi.add_apply,add_div,zero_add] using hx.add hy

theorem WeightedTest.translate_le [Countable I] [IsProbabilityMeasure Q]
    {F : (I → ℝ) → ℝ} (hF : WeightedTest w F) (hw : ∀ i, 0 < w i)
    (hm : ∀ i, Measurable (fun v => Y v i)) (hy : ∀ᵐ v ∂Q, WeightedNull w (Y v))
    (hg : WeightedNull w g) {ε : ℝ} (he : 0 < ε) (hb : ∀ i, |g i| ≤ ε*w i) :
    |(∫ v, F (Y v+g) ∂Q) - ∫ v, F (Y v) ∂Q| ≤ ε := by
  have hi := hF.integrable hw hm hy
  have hi' := hF.integrable hw (Y := fun v => Y v+g)
    (fun i => (hm i).add measurable_const) (hy.mono fun _ h => h.add hg)
  rw [← integral_sub hi' hi]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono_ae (hi'.sub hi).abs (integrable_const ε) ?_).trans_eq ?_
  · filter_upwards [hy] with v hv
    exact hF.2 _ _ (hv.add hg) hv ε he (fun i => by
      simpa only [Pi.add_apply,add_sub_cancel_left] using hb i)
  rw [integral_const,probReal_univ,one_smul]

theorem WeightedSeparated.translate [Countable I] [IsProbabilityMeasure Q]
    {Z : W → I → ℝ} {Y' : V → I → ℝ}
    (hw : ∀ i, 0 < w i) (hm : ∀ i, Measurable (fun v => Y v i))
    (hy : ∀ᵐ v ∂Q, WeightedNull w (Y v)) (hg : WeightedNull w g)
    (ht : ∀ v, Y' v = Y v + g) {ε : ℝ} (he : 0 < ε)
    (hb : ∀ i, |g i| ≤ ε/2*w i) (h : WeightedSeparated w ε Q Y' R Z) :
    WeightedSeparated w (ε/2) Q Y R Z := by
  obtain ⟨F,hF,hf⟩ := h
  refine ⟨F,hF,?_⟩
  simp_rw [ht] at hf
  have hi := hF.translate_le hw hm hy hg (half_pos he) hb
  linarith [abs_sub_le (∫ v, F (Y v+g) ∂Q) (∫ v, F (Y v) ∂Q) (∫ z, F (Z z) ∂R)]

end NonparametricBayes
