/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.Doob

/-! # Topological Doob consistency

GV (2017), Theorem 6.9, pp. 129–130. A measurable reconstruction on the
infinite data sigma algebra can agree with the parameter only almost surely.
Second countability supplies a common exceptional set for all neighborhoods.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace NonparametricBayes

/-- Prior-almost every truth has strong posterior consistency simultaneously
for all neighborhoods. A set outside a measurable basic neighborhood is
controlled by monotonicity, even if the larger neighborhood is not measurable. -/
theorem doob_consistent {Θ Z : Type*} [MeasurableSpace Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] [TopologicalSpace Θ] [SecondCountableTopology Θ] [OpensMeasurableSpace Θ]
    [MeasurableSpace Z] {X : ℕ → Type*} [mx : ∀ n, MeasurableSpace (X n)]
    (π : Measure Θ) [IsFiniteMeasure π] (K : Kernel Θ Z) [IsMarkovKernel K]
    {Y : ∀ n, Z → X n} (hy : ∀ n, Measurable (Y n))
    (F : Filtration ℕ (inferInstance : MeasurableSpace (Θ × Z)))
    (hF : ∀ n, (mx n).comap (fun p : Θ × Z => Y n p.2) = F n)
    (g : Θ × Z → Θ) (hg : Measurable[⨆ n, F n] g)
    (hrec : g =ᵐ[π ⊗ₘ K] Prod.fst) :
    ∀ᵐ θ ∂π, ∀ᵐ z ∂K θ, ∀ V ∈ 𝓝 θ,
      Tendsto (fun n => condDistrib Prod.fst (fun p : Θ × Z => Y n p.2)
        (π ⊗ₘ K) (Y n z) Vᶜ) atTop (𝓝 0) := by
  let I := ↥(countableBasis Θ)
  let U : I → Set Θ := fun i => i.val
  have hu (i : I) : MeasurableSet (U i) :=
    (isOpen_of_mem_countableBasis i.property).measurableSet
  have he (i : I) : AEStronglyMeasurable[⨆ n, F n]
      (fun p : Θ × Z => (U i).indicator (1 : Θ → ℝ) p.1) (π ⊗ₘ K) := by
    let f := (U i).indicator (1 : Θ → ℝ)
    have hf : Measurable f := measurable_const.indicator (hu i)
    refine ⟨fun p => f (g p), (hf.comp hg).stronglyMeasurable, ?_⟩
    filter_upwards [hrec] with p hp
    exact congrArg f hp.symm
  filter_upwards [ae_tendsto_doob_events π K hy F hF U hu he] with θ hθ
  filter_upwards [hθ] with z hz
  intro V hV
  obtain ⟨s, hs, hθs, hsv⟩ := (isBasis_countableBasis Θ).mem_nhds_iff.mp hV
  let i : I := ⟨s,hs⟩
  let R := fun n => condDistrib Prod.fst (fun p : Θ × Z => Y n p.2) (π ⊗ₘ K) (Y n z)
  have ht : Tendsto (fun n => (R n).real (U i)) atTop (𝓝 1) := by
    have h := hz i
    rw [indicator_of_mem (show θ ∈ U i from hθs), Pi.one_apply] at h
    exact h
  have hc : Tendsto (fun n => (R n).real (U i)ᶜ) atTop (𝓝 0) := by
    simp_rw [probReal_compl_eq_one_sub (hu i)]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
  have he' : Tendsto (fun n => R n (U i)ᶜ) atTop (𝓝 0) := by
    have ht' := ENNReal.tendsto_ofReal hc
    rw [ENNReal.ofReal_zero] at ht'
    exact ht'.congr' (.of_forall fun n => ofReal_measureReal (measure_ne_top (R n) (U i)ᶜ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he'
    (.of_forall fun _ => bot_le) (.of_forall fun _ => measure_mono (compl_subset_compl.mpr hsv))

end NonparametricBayes
