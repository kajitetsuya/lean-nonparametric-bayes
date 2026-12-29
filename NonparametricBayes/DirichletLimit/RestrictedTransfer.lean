/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.CommonRestriction

/-! # Conditional comparison using a common almost-everywhere envelope
GV (2017), Theorem 12.2, pp. 364–365, Only one integrable measurable representative on the good set is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

open BridgeLimit
open scoped Topology

variable {X I : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {G : X → ℝ}
    {f : I → X → ℝ} {A : Set X}

theorem eventually_brackets_restricted_transfer (h : IsDirichletProcess α D)
    (hg : Measurable G) (hi : Integrable G α) (hp : ∀ z, 0 ≤ G z)
    (ha : MeasurableSet A) (h₀ : α Aᶜ = 0)
    (hf : ∀ j, Measurable (f j)) (hF : ∀ z ∈ A, ∀ j, |f j z| ≤ G z)
    {x : ∀ n, Fin n → X} (hx : ∀ n i, x n i ∈ A)
    {Q : ℕ → Measure (ProbabilityMeasure X)} [∀ n, IsProbabilityMeasure (Q n)]
    (hq : ∀ᶠ n in atTop, IsDirichletProcess (α+∑ j, Measure.dirac (x n j)) (Q n))
    {target : ((I → ℝ) → ℝ) → ℝ} {r : ℕ → ℝ} (hc : ∀ᶠ n in atTop, Controls (x n) f target (r n))
    (hr : Tendsto r atTop (𝓝 0))
    {b : ℝ} (he : Tendsto (fun n => empirical G (x n)) atTop (𝓝 b)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Brackets α D (x n) f (Q n) target ε := by
  let g := fun j => A.indicator (f j)
  have hm (j) : Measurable (g j) := (hf j).indicator ha
  have ht : ∀ z ∈ A, ∀ j, f j z = g j z := fun _ hz _ => (indicator_of_mem hz _).symm
  have hs (j z) : |g j z| ≤ G z := by
    by_cases hz : z ∈ A
    · rw [← ht z hz];exact hF z hz j
    rw [show g j z = 0 from indicator_of_notMem hz _,abs_zero]
    exact hp _
  have hw := eventually_brackets_posterior_transfer h hg hi hp hm hs hq
    (hc.mono fun n hn => controls_same (hx n) ht hf hm hn) hr he
  intro ε hε
  filter_upwards [hw ε hε,hq] with n hn hq'
  exact brackets_same h ha h₀ (hx n) ht hq' hn

theorem memLp_sqrt_toReal {μ : Measure X} {W : X → ℝ≥0∞}
    (hw : Measurable W) (hi : (∫⁻ x, W x ∂μ) < ⊤) :
    MemLp (fun x => √(W x).toReal) 2 μ := by
  apply (memLp_two_iff_integrable_sq hw.ennreal_toReal.sqrt.aestronglyMeasurable).mpr
  simp_rw [sq_sqrt ENNReal.toReal_nonneg]
  exact integrable_toReal_of_lintegral_ne_top hw.aemeasurable hi.ne

theorem exists_outer_envelope {μ : Measure X} {W : X → ℝ≥0∞}
    (hw : Measurable W) (hi : (∫⁻ x, W x ∂μ) < ⊤)
    (hu : ∀ z, ENNReal.ofReal (G z^2) ≤ W z) :
    ∃ H : X → ℝ, MemLp H 2 μ ∧ (∀ z, |G z| ≤ H z) ∧
      ∃ B : X → ℝ, Measurable B ∧ (∀ z, 0 ≤ B z) ∧ MemLp B 2 μ ∧
      ∃ A : Set X, MeasurableSet A ∧ μ Aᶜ = 0 ∧ ∀ z ∈ A, H z = B z := by
  let B := fun z => √(W z).toReal
  let A := {z | W z < ⊤}
  let H := A.piecewise B (fun z => |G z|)
  have ha : MeasurableSet A := measurableSet_lt hw measurable_const
  have he := ae_lt_top hw hi.ne
  have h := memLp_sqrt_toReal hw hi
  refine ⟨H,h.ae_eq (he.mono fun z hz => (A.piecewise_eq_of_mem B (fun z => |G z|) (show z ∈ A from hz)).symm),
    ?_,B,by unfold B;fun_prop,fun _ => sqrt_nonneg _,h,A,ha,ae_iff.mp he,?_⟩
  · intro z
    by_cases hz : z ∈ A
    · rw [show H z = B z from A.piecewise_eq_of_mem B (fun z => |G z|) hz]
      apply le_sqrt_of_sq_le
      rw [sq_abs]
      exact (ENNReal.ofReal_le_iff_le_toReal (show W z < ⊤ from hz).ne).mp (hu z)
    exact le_of_eq (A.piecewise_eq_of_notMem B (fun z => |G z|) hz).symm
  exact fun _ hz => A.piecewise_eq_of_mem B (fun z => |G z|) hz

end NonparametricBayes.OuterTest
