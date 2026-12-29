/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.ResidualTransfer

/-! # A posterior transfer inequality for arbitrary regression rules
Rosa, arXiv:2512.20503v1, Theorem 3. The sampling distribution may be misspecified. Only
the design marginal needs to be iid for the Gram bound. The
empirical-loss event may depend on the data.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {X ι Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {Q : Measure Ω} {K : Kernel Ω Θ} [IsMarkovKernel K]

theorem outer_risk_le {A B : Set Θ} {E : Ω → Set Θ} {S : Set Ω}
    (hb : MeasurableSet B) (hs : ∀ y ∉ S, A ⊆ B ∪ E y) :
    (∫⁻ y, K y A ∂Q) ≤ Q S + (∫⁻ y, K y B ∂Q) + (∫⁻ y, K y (E y) ∂Q) := by
  let T := toMeasurable Q S
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  have h (y) : K y A ≤ T.indicator (1 : Ω → ℝ≥0∞) y + (K y B+K y (E y)) := by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem (subset_toMeasurable Q S hy),Pi.one_apply]
      exact prob_le_one.trans le_self_add
    exact ((measure_mono (hs y hy)).trans (measure_union_le _ _)).trans le_add_self
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_add_left (show Measurable (T.indicator (1 : Ω → ℝ≥0∞)) from measurable_const.indicator ht),lintegral_add_left (K.measurable_coe hb),
    lintegral_indicator_one ht,measure_toMeasurable,add_assoc]

variable [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] {R r s θ e a b : ℝ} {n : ℕ} {f : X → ι → ℝ}
    {m : X → ℝ} {g : Θ → X → ℝ}

theorem sample_transfer_le (hn : 0 < n) (ht : θ ∈ Ioc (0:ℝ) 1)
    (hs : 0 < s) (hr : 0 < R)
    (hf : Measurable f) (hb : ∀ᵐ x ∂P, f x ⬝ᵥ f x ≤ R)
    (hS : (s • (1 : Matrix ι ι ℝ)-population P f).PosSemidef)
    (hl : ∀ v, r*(v ⬝ᵥ v) ≤ form (population P f) v)
    (hd : θ*s ≤ r)
    (hj : (Fintype.card ι:ℝ) ≤ exp (exponent n θ s R / 800))
    {x : Ω → Fin n → X} (hx : MeasurePreserving x Q (sample P n))
    {A B : Set Θ} {E : Ω → Set Θ} (hB : MeasurableSet B)
    (hm : UniformApprox f m b) (ha : ∀ z ∉ B, UniformApprox f (g z) a)
    (hi : ∀ z ∉ B, Integrable (fun u => (g z u-m u)^2) P)
    (he : ∀ y, ∀ z ∉ E y, empiricalLoss (x y) (fun u => g z u-m u) ≤ n*e^2)
    (hA : ∀ z ∈ A, 8*e^2+10*(a+b)^2 < ∫ u, (g z u-m u)^2 ∂P) :
    (∫⁻ y, K y A ∂Q) ≤ ENNReal.ofReal (exp (1-exponent n θ s R/800)) +
      (∫⁻ y, K y B ∂Q) + (∫⁻ y, K y (E y) ∂Q) := by
  let F := {u : Fin n → X | ¬ Stable f (population P f) r s u}
  have hq := Measure.le_map_apply hx.measurable.aemeasurable F (μ := Q)
  rw [hx.map_eq] at hq
  have hu := hq.trans (frame_le hn ht hs hr hf hb hS hl hd hj)
  refine le_trans (outer_risk_le (S := x ⁻¹' F) hB ?_) (add_le_add (add_le_add hu le_rfl) le_rfl)
  intro y hy z hz
  have h₀ : Stable f (population P f) r s (x y) := not_not.mp hy
  by_contra h
  have h₁ : z ∉ B := fun hh => h (.inl hh)
  have h₂ : z ∉ E y := fun hh => h (.inr hh)
  exact (hA z hz).not_ge (uniform_transfer_le hn hf hb h₀ (hi z h₁) (he y z h₂) (ha z h₁) hm)

end NonparametricBayes.EmpiricalGram
