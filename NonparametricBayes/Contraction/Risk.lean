/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.Cover
public import NonparametricBayes.Contraction.Evidence
public import NonparametricBayes.Contraction.Rates

/-!
# Finite-sample contraction from an evidence witness and composite tests

A generalization of the proof mechanism of GV (2017) Theorem 8.9, pp. 197–198.
No independent sampling, entropy asymptotics, or KL bounds enter the interface.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [SFinite P] {π : Measure Θ} [SFinite π]
    {w : X → Θ → ℝ≥0∞} {A S W : Set Θ} {Q : Θ → Measure X}

omit [SFinite P] [SFinite π] in
/-- A test need only control alternatives on a sieve. Elsewhere pay their prior
mass, assuming each weighted sampling law has mass at most one. -/
theorem sieve_miss_le (w : X → Θ → ℝ≥0∞) (b : X → ℝ≥0∞)
    (ha : MeasurableSet A)
    (hb : ∀ x, b x ≤ 1) (hm : ∀ θ ∈ A, (∫⁻ x, w x θ ∂P) ≤ 1)
    {β : ℝ≥0∞} (ht : ∀ θ ∈ A ∩ S, (∫⁻ x, b x * w x θ ∂P) ≤ β) :
    (∫⁻ θ in A, ∫⁻ x, b x * w x θ ∂P ∂π) ≤ β * π A + π Sᶜ := by
  calc
    _ ≤ ∫⁻ θ in A, β + Sᶜ.indicator 1 θ ∂π := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem ha] with θ hθ
      by_cases h : θ ∈ S
      · exact (ht θ ⟨hθ, h⟩).trans le_self_add
      rw [indicator_of_mem (mem_compl h), Pi.one_apply]
      apply le_trans _ ((hm θ hθ).trans le_add_self)
      exact lintegral_mono fun x => (mul_le_mul' (hb x) le_rfl).trans (one_mul _).le
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, setLIntegral_const]
      exact add_le_add le_rfl ((setLIntegral_le_lintegral A _).trans
        (lintegral_indicator_one_le _))

/-- A prior reserve, a pointwise likelihood lower-tail estimate averaged over
the witness, and a test imply an explicit expected posterior mass bound.
The laws used to construct the test need only dominate the weighted truth on
the tested alternatives. This permits loss of mass at singular components. -/
theorem risk_le_of_testable (F : X → Measure Θ) [∀ x, IsProbabilityMeasure (F x)]
    (hw : Measurable (Function.uncurry w))
    (hfin : ∀ᵐ x ∂P, (∫⁻ θ, w x θ ∂π) < ∞)
    (hA : MeasurableSet A)
    {c d r α β : ℝ≥0∞} (hz : c * d ≠ 0) (hr : r ≠ 0) (hrt : r ≠ ∞)
    (hm : d + r ≤ π W)
    (hmass : ∀ θ ∈ A, (∫⁻ x, w x θ ∂P) ≤ 1)
    (hdom : ∀ θ ∈ A ∩ S, P.withDensity (fun x => w x θ) ≤ Q θ)
    (ht : Testable P Q (A ∩ S) α β) :
    (∫⁻ x, weightedUpdate π (w x) (F x) A ∂P) ≤
      α + (∫⁻ θ in W, P {x | w x θ < c} ∂π) / r +
        (c * d)⁻¹ * (β * π A + π Sᶜ) := by
  obtain ⟨a, ha, hle, hsize, hmiss⟩ := ht
  let b := fun x => 1 - a x
  have hb : Measurable b := measurable_const.sub ha
  have hsplit : ∀ x, 1 ≤ a x + b x := fun x => (add_tsub_cancel_of_le (hle x)).ge
  let Z := fun x => ∫⁻ θ, w x θ ∂π
  have hZ : Measurable Z := hw.lintegral_prod_right
  let E := {x | Z x < c * d} ∪ {x | ¬Z x < ∞}
  have hE : MeasurableSet E :=
    (measurableSet_lt hZ measurable_const).union (measurableSet_lt hZ measurable_const).compl
  have he : P E ≤ (∫⁻ θ in W, P {x | w x θ < c} ∂π) / r := by
    apply (measure_union_le _ _).trans
    rw [show P {x | ¬Z x < ∞} = 0 from ae_iff.mp hfin, add_zero]
    apply (ENNReal.le_div_iff_mul_le (.inl hr) (.inl hrt)).mpr
    rw [mul_comm]
    exact evidence_failure_mul_le P hw hm c
  have h0 : ∀ x ∉ E, c * d ≤ Z x := fun _ hx => le_of_not_gt (fun h => hx (.inl h))
  have h1 : ∀ x ∉ E, Z x < ∞ := fun _ hx => Classical.byContradiction fun h => hx (.inr h)
  apply (expected_update_le F hw hA ha hb hsplit hE hz h0 h1).trans
  refine add_le_add (add_le_add hsize he) (mul_le_mul' le_rfl ?_)
  apply sieve_miss_le w b hA (fun x => tsub_le_self) hmass
  intro θ hθ
  have hwθ : Measurable (fun x => w x θ) := hw.comp (measurable_id.prodMk measurable_const)
  calc
    _ = ∫⁻ x, b x ∂P.withDensity (fun x => w x θ) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hwθ hb]
      simp only [Pi.mul_apply, mul_comm]
    _ ≤ _ := (lintegral_mono' (hdom θ hθ) le_rfl).trans (hmiss θ hθ)

end NonparametricBayes
