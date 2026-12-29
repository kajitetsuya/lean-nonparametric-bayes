/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.TwoModelEvidence

/-! # Two-model consistency from separate evidence comparisons
GV (2017), Corollary 10.26, p. 302. S is the wrong model.
The denominator has mass at least a exp(−n ε²). Only the
wrong model needs tests. Its rate x can exceed the witness
rate ε. The weighted near-ball mass is compared to a separately.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem posterior_wrongModel_tendsto_zero {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P]
    {Θ Y : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (Θ n) (Fin n → X)]
    {prior : ∀ n, Measure (Θ n)} [∀ n, IsFiniteMeasure (prior n)]
    {q : ∀ n, Kernel (Θ n) X} [∀ n, IsMarkovKernel (q n)]
    {Q : ∀ n, Kernel (Θ n) (Fin n → X)} [∀ n, IsMarkovKernel (Q n)]
    {R : ∀ n, Kernel (Fin n → X) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (Q n) (R n))
    (hQ : ∀ n θ, Q n θ = sampleLaw (q n θ) n)
    {κ E M : ℝ} (hm : 2 ≤ M) (hE : 0 ≤ E) (hk : E+9 ≤ κ*M^2)
    {S W : ∀ n, Set (Θ n)} (hs : ∀ n, MeasurableSet (S n))
    {d : ∀ n, Θ n → ℝ} (hd : ∀ n, Measurable (d n))
    {x ε : ℕ → ℝ} {a : ℕ → ℝ≥0∞}
    (ht : Tendsto (fun n : ℕ => n*(ε n)^2) atTop atTop)
    (hw : ∀ᶠ n in atTop, MeasurableSet (W n) ∧ 0 < a n ∧ a n ≠ ∞ ∧
      a n*layerDecay (n*(ε n)^2) ≤ prior n (W n) ∧
      ∀ θ ∈ W n, kl P (q n θ) ≤ ENNReal.ofReal ((ε n)^2) ∧
        logMoment P (q n θ) 2 ≤ ENNReal.ofReal ((ε n)^2))
    (hp : ∀ᶠ n in atTop, 0 < ε n ∧ ε n ≤ x n ∧
      prior n (S n) ≤ a n * ENNReal.ofReal (exp (n*(x n)^2)))
    (hb : Tendsto (fun n => ENNReal.ofReal (exp (3*(n*(ε n)^2))) *
      (prior n (innerModel (S n) (d n) (M*x n))/a n)) atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, ∃ (e : Θ n → Θ n → ℝ) (u : Y n → Θ n → ℝ) (ξ : ℝ),
      (∀ y, ∀ i ∈ S n, ∀ j ∈ S n, e i j ≤ u y i + u y j) ∧
      (∀ v ≥ x n, ∃ C : Finset (Y n), (C.card:ℝ) ≤ exp (E*(n*(x n)^2)) ∧
        StrictNet {z | z ∈ S n ∧ d n z ≤ 2*v} u (min (v/3) (3*ξ*v/4)) C) ∧
      ∀ v ≥ x n, ∀ θ ∈ S n, v ≤ d n θ →
        Testable (sampleLaw P n) (Q n) {z | z ∈ S n ∧ e θ z < ξ*v}
          (layerDecay (n*κ*v^2)) (layerDecay (n*κ*v^2))) :
    Tendsto (fun n => ∫⁻ z, R n z (S n) ∂sampleLaw P n) atTop (𝓝 0) ∧
      OddsVanish atTop (sampleLaw P) R S ∧
      OddsDiverge atTop (sampleLaw P) R (fun n => (S n)ᶜ) := by
  suffices he : Tendsto (fun n => ∫⁻ z, R n z (S n) ∂sampleLaw P n) atTop (𝓝 0) ∧
      Rejects atTop (sampleLaw P) R S by
    refine ⟨he.1,(oddsVanish_iff hs).mpr he.2,
      (oddsDiverge_iff (fun n => (hs n).compl)).mpr ?_⟩
    simpa only [compl_compl] using he.2
  let ν := fun n (_ : Unit) => prior n
  let B := fun n (_ : Unit) => innerModel (S n) (d n) (M*x n)
  refine tendsto_adaptive_iid (Y := Y) (W := W) (ν := ν) (B := B)
    (v := fun n => (ε n)^2) hR hQ hs ht ht ?_ ?_ ?_
  · have hu := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2:ℝ≥0∞)))
      (Or.inr ENNReal.zero_ne_top) hb (Or.inr (by finiteness))
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [hw] with n hn
    obtain ⟨_,ha,hf,hW,_⟩ := hn
    simpa [ν,B] using inv_witnessBudget_mul_le (u := prior n (B n ())) ha hf hW (measure_ne_top _ _)
  · filter_upwards [hw] with n hn
    obtain ⟨hW,ha,_,hh,hi⟩ := hn
    exact ⟨sq_nonneg _,hW,lt_of_lt_of_le (ENNReal.mul_pos ha.ne'
      (ENNReal.ofReal_pos.mpr (exp_pos _)).ne') hh,hi⟩
  filter_upwards [hw,hp,hc] with n hn hpn hcn
  obtain ⟨_,_,_,hW,_⟩ := hn
  obtain ⟨hε,hx,hS⟩ := hpn
  obtain ⟨e,u,ξ,htri,hnet,hT⟩ := hcn
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hx 2) (Nat.cast_nonneg (α := ℝ) n)
  have he := wrong_model_covers (hs n) (hd n) e u (hε.trans_le hx) (by positivity) hv
    hm hE hk (weighted_model_ratio_le hv hW hS) htri hnet hT
  exact ⟨_,_,_,_,_,_,_,_,_,_,he⟩

end NonparametricBayes
