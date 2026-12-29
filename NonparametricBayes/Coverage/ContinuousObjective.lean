/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.CompactChoice

/-! # One measurable choice for limits of continuous objectives
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equation (2.5), p. 6. The deterministic choice agrees with a maximizer on every data point admitting uniform convergence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open scoped Topology

variable {S : Set ℝ} [CompactSpace S] [Nonempty S]
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y]

def objective (F : ℕ → Y → C(S,ℝ)) (y : Y) : C(S,ℝ) := limUnder atTop (fun n => F n y)

def chooseMax (F : ℕ → Y → C(S,ℝ)) (y : Y) : ℝ := first (objective F y)

theorem chooseMax_measurable {F : ℕ → Y → C(S,ℝ)} (hf : ∀ n, Continuous (F n)) :
    Measurable (chooseMax F) :=
  first_measurable (F := objective F)
    (StronglyMeasurable.limUnder (l := atTop) (fun n => (hf n).stronglyMeasurable))

omit [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y] in
theorem chooseMax_mem (F : ℕ → Y → C(S,ℝ)) (y : Y) : chooseMax F y ∈ S :=
  (first (objective F y)).property

omit [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y] in
theorem le_chooseMax {F : ℕ → Y → C(S,ℝ)} {y : Y} {g : ℝ → ℝ}
    (h : TendstoUniformly (fun n (x : S) => F n y x) (fun x => g x) atTop)
    (x : ℝ) (hx : x ∈ S) : g x ≤ g (chooseMax F y) := by
  have hc : Continuous (fun a : S => g a) :=
    h.continuous (Eventually.of_forall fun n => (F n y).continuous).frequently
  let G : C(S,ℝ) := ⟨_,hc⟩
  have ht : Tendsto (fun n => F n y) atTop (𝓝 G) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr h
  have hh : objective F y = G := ht.limUnder_eq
  unfold chooseMax
  rw [hh]
  exact (isLeast_peaks G).1 ⟨x,hx⟩

end NonparametricBayes.AdaptiveCredibleBall
