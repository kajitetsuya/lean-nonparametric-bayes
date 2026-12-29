/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.MarginalComparison

/-! # Oracle floors and witness exponents for the MMLE
Rousseau and Szabó, arXiv:1504.04814v3, PDF pp. 6–10.
Retain the restriction inside the infimum in (2.3)'s
definition of the oracle. Require at least one eligible radius
when using a finite lower bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

def eligibleCosts {Λ : Type*} (ε : Λ → ℝ) (b : ℝ) :=
  {t | b ≤ t ∧ ∃ a, (ε a)^2 = t}

def mmleOracleSq {Λ : Type*} (ε : Λ → ℝ) (b : ℝ) :=
  max b (sInf (eligibleCosts ε b))

theorem mmleOracleSq_eq {Λ : Type*} {ε : Λ → ℝ} {b : ℝ}
    (he : (eligibleCosts ε b).Nonempty) :
    mmleOracleSq ε b = sInf (eligibleCosts ε b) :=
  max_eq_right (le_csInf he fun _ h => h.1)

theorem mmleOracleSq_le {Λ : Type*} {ε : Λ → ℝ} {b : ℝ} {a : Λ}
    (he : b ≤ (ε a)^2) : mmleOracleSq ε b ≤ (ε a)^2 :=
  max_le he (csInf_le ⟨b,fun _ h => h.1⟩ ⟨he,a,rfl⟩)

variable {X Θ Λ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} [IsProbabilityMeasure P] {K : Kernel Θ X} [IsMarkovKernel K]
    {prior : Λ → Measure Θ} [∀ a, IsProbabilityMeasure (prior a)]
    {w : X → Θ → ℝ≥0∞}

/-- Some set of prior mass at least `exp (-v)` has divergence and centered second log moment at
most `v`, with the correct likelihood ratios. -/
def AnchorBudget (P : Measure X) [IsProbabilityMeasure P]
    (K : Kernel Θ X) [IsMarkovKernel K] (p : Measure Θ)
    (w : X → Θ → ℝ≥0∞) (v : ℝ) :=
  ∃ W : Set Θ, MeasurableSet W ∧ layerDecay v ≤ p W ∧
    ∀ θ ∈ W, (fun x => w x θ) =ᵐ[P] (K θ).rnDeriv P ∧
      ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ v ∧
        centeredLogMoment P (K θ) 2 hf ≤ ENNReal.ofReal v

theorem AnchorBudget.measure_marginal_lt_layerDecay_le (hw : Measurable (Function.uncurry w))
    {v t : ℝ}
    {a : Λ} (h : AnchorBudget P K (prior a) w v) (ht : 0 < t) (hv : 24*v ≤ t) :
    P {x | marginal prior w a x < layerDecay (t/8)} ≤ ENNReal.ofReal (24/t) := by
  obtain ⟨W,hW,hm,hi⟩ := h
  have he : v ≤ t/24 := by linarith
  refine anchor_tail_le hw hW (fun θ hθ => (hi θ hθ).1) ht
    ((transport_decay_mono he).trans hm) ?_
  intro θ hθ
  obtain ⟨hf,hk,hh⟩ := (hi θ hθ).2
  exact ⟨hf,hk.trans he,hh.trans (ENNReal.ofReal_le_ofReal he)⟩

omit [∀ a, IsProbabilityMeasure (prior a)] in
/-- Translate the squared rate of one witness into the total
comparison budget. The relative radius constant is squared. -/
theorem anchorBudget_add_sq_mul_sq_of_radius {a : Λ} {W : Set Θ} (hW : MeasurableSet W)
    {n r s C M L : ℝ} (hn : 0 ≤ n) (hr : 0 ≤ r) (hM : r ≤ M*s)
    (hc : 0 ≤ C) (h : layerDecay (C*(n*r^2)) ≤ prior a W)
    (hv : ∀ θ ∈ W, (fun x => w x θ) =ᵐ[P] (K θ).rnDeriv P)
    (hi : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ n*(L*r)^2 ∧
      centeredLogMoment P (K θ) 2 hf ≤ ENNReal.ofReal (n*(L*r)^2)) :
    AnchorBudget P K (prior a) w ((C+L^2)*M^2*(n*s^2)) := by
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hM 2) hn
  have hh : C*(n*r^2)+n*(L*r)^2 ≤ (C+L^2)*M^2*(n*s^2) := by
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ C+L^2 by positivity)]
  have hp : n*(L*r)^2 ≤ (C+L^2)*M^2*(n*s^2) := by
    linarith [show 0 ≤ C*(n*r^2) by positivity]
  refine ⟨W,hW,(transport_decay_mono (by linarith [show 0 ≤ n*(L*r)^2 by positivity])).trans h,?_⟩
  intro θ hθ
  obtain ⟨hf,hk,ht⟩ := hi θ hθ
  exact ⟨hv θ hθ,hf,hk.trans hp,ht.trans (ENNReal.ofReal_le_ofReal hp)⟩

omit [MeasurableSpace Θ] in
theorem cutoff_transport_lt {r δ v : ℝ} (ψ : Θ → Θ) (S : Set Θ) (d : Θ → ℝ)
    (e : Θ → Θ → ℝ) (ht : ∀ θ ∈ S, d (ψ θ) ≤ d θ + e θ (ψ θ))
    (hd : ∀ θ ∈ S, d θ ≤ r → e θ (ψ θ) ≤ δ) (hv : r+δ < v) :
    ∀ θ ∈ S, d θ ≤ r → d (ψ θ) < v :=
  fun θ hs h => (ht θ hs).trans_lt ((add_le_add h (hd θ hs h)).trans_lt hv)

end NonparametricBayes
