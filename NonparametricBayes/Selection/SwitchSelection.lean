/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.SwitchTesting

/-! # Selected posterior mass in the switching example
Rousseau and Szabó, arXiv:1504.04814v3, Corollary 2.1,
PDF p. 10, (2.11). Every selector that maximizes the
likelihood at the ordinary tokens gives the same tail.
No condition on the selector at the extra token is necessary.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Classical
namespace NonparametricBayes.SwitchGrid
attribute [local instance] discreteOption measurableSingletonClass_option
    isProbabilityMeasure_tokenLaw isMarkovKernel_experiment

variable {k : ℕ} [NeZero k] {r : ℝ} {α : ℝ≥0∞}

def winner (k : ℕ) [NeZero k] (y : Token k) : Fin k := y.getD 0

variable [MeasurableSpace Space] [BorelSpace Space]

def Wins (r : ℝ) (α : ℝ≥0∞) (L : Token k → Fin k) :=
  ∀ᵐ y ∂tokenLaw k, ∀ l, evidence r α l y ≤ evidence r α (L y) y

theorem winner_wins (hr : 0 < r) (hu : 3*r < 1) (ha : α < 1) (k : ℕ) [NeZero k] :
    Wins r α (winner k) := by
  filter_upwards [token_ae k] with y hy
  obtain ⟨j,rfl⟩ := hy
  intro i
  change evidence r α i (some j) ≤ evidence r α j (some j)
  rcases eq_or_ne i j with h|h
  · rw [h]
  exact (strict_winner_lt hr hu ha h).le

theorem Wins.ae_identifies_eq (hr : 0 < r) (hu : 3*r < 1) (ha : α < 1)
    {L : Token k → Fin k} (hL : Wins r α L) :
    ∀ᵐ y ∂tokenLaw k, y = some (L y) := by
  filter_upwards [token_ae k,hL] with y hy h
  obtain ⟨i,rfl⟩ := hy
  by_contra hn
  have hh : L (some i) ≠ i := fun he => hn (congrArg some he.symm)
  exact (strict_winner_lt hr hu ha hh).not_ge (h i)

def Versions (hr : 0 < r) (ha : α ≤ 1) (R : Fin k → Kernel (Token k) Space)
    [∀ i, IsMarkovKernel (R i)] :=
  ∀ i, let _ := isProbabilityMeasure_prior r ha i
       IsPosterior (prior r α i) (experiment k hr) (R i)

theorem versions_exist (hr : 0 < r) (ha : α ≤ 1) (k : ℕ) [NeZero k] :
    ∃ R : Fin k → Kernel (Token k) Space, ∃ _ : ∀ i, IsMarkovKernel (R i), Versions hr ha R := by
  have hm (i : Fin k) : IsMarkovKernel (switchUpdate hr ha i) := by
    have := isProbabilityMeasure_prior r ha i
    unfold switchUpdate
    infer_instance
  exact ⟨switchUpdate hr ha,hm,fun i => isPosterior_switchUpdate_correct hr ha i⟩

theorem lintegral_tokenLaw_eq_one_sub (hr : 0 < r) (hu : 3*r < 1) (ha : α < 1)
    {L : Token k → Fin k} (hL : Wins r α L)
    {R : Fin k → Kernel (Token k) Space} [∀ i, IsMarkovKernel (R i)]
    (hR : Versions hr ha.le R) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    (∫⁻ y, R (L y) y {x | s ≤ ‖x‖} ∂tokenLaw k) = 1-α := by
  have h : (fun y => R (L y) y {x | s ≤ ‖x‖}) =ᵐ[tokenLaw k] fun _ => 1-α := by
    filter_upwards [hL.ae_identifies_eq hr hu ha] with y hy
    have he := posterior_winner_eq hr hu ha.le (L y) (hR (L y))
      (A := {x | s ≤ ‖x‖}) (measurableSet_le measurable_const (by fun_prop))
      (by simpa using hs.not_ge) (by simpa only [mem_ofPred_eq,emit_self hr] using hs')
    exact (congrArg (fun z => R (L y) z {x | s ≤ ‖x‖}) hy).trans he
  rw [lintegral_congr_ae h,lintegral_const,measure_univ,mul_one]

omit [NeZero k] in
theorem switch_residual_eq_zero (r : ℝ) (α : ℝ≥0∞) (l : Fin k) :
    (∫⁻ θ in (supportSet r l)ᶜ, envelope r l θ univ ∂prior r α l) = 0 := by
  have hz : prior r α l (supportSet r l)ᶜ = 0 := ae_iff.mp (ae_mem_supportSet r α l)
  rw [Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure]

theorem exists_kl_eq_zero_and_centeredLogMoment_eq_zero (hr : 0 < r) (hu : 3*r < 1)
    {x : Space} (hx : ‖x‖ ≤ r) :
    ∃ h : Hellinger.FiniteKL (tokenLaw k) (experiment k hr x),
      Hellinger.kl (tokenLaw k) (experiment k hr x) = 0 ∧
      Hellinger.centeredLogMoment (tokenLaw k) (experiment k hr x) 2 h = 0 := by
  have he : experiment k hr x = tokenLaw k := law_eq_tokenLaw k hr hu hx
  have hh : Hellinger.kl (tokenLaw k) (experiment k hr x) = 0 := by
    rw [Hellinger.kl,he,InformationTheory.klDiv_self]
  have hf : Hellinger.FiniteKL (tokenLaw k) (experiment k hr x) :=
    hh.trans_lt ENNReal.zero_lt_top
  refine ⟨hf,hh,?_⟩
  unfold Hellinger.centeredLogMoment
  rw [hh,he]
  refine le_bot_iff.mp (lintegral_eq_zero_iff (by fun_prop) |>.mpr ?_ |>.le)
  filter_upwards [llr_self (tokenLaw k)] with y hy
  simp [hy]

end NonparametricBayes.SwitchGrid
