/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.OracleResidual

/-! # Adaptive contraction under matched local tests
GV (2017), Theorem 10.3 and Remark 10.4, pp. 273–276.
Here ν already incorporates the model prior weights. The
witness mass lower bound may be just the contribution of the
oracle component. Weighted tests are explicitly required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- The hypotheses of the adaptation theorem for one sample size: model weights, prior mass
comparisons, local covers, and tests for every model. -/
def OracleRow {Θ X I Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (n : ℕ) (P : Measure X) (Q : Kernel Θ X) (prior : Measure Θ)
    (ν : I → Measure Θ) (S : I → Set Θ)
    (d : Θ → ℝ) (x : I → ℝ) (ε H D E K L : ℝ) (a : ℝ≥0∞)
    (e : Θ → Θ → ℝ) (u : Y → Θ → ℝ) (m F ξ : I → ℝ) :=
  prior = Measure.sum ν ∧ 0 < ε ∧ (∀ i, MeasurableSet (S i)) ∧
  (∀ i, 0 < x i) ∧ (∀ i, 0 < m i) ∧
  (∑' i, ENNReal.ofReal (m i)) ≤ ENNReal.ofReal (exp (n*ε^2)) ∧
  (∀ i, 0 ≤ F i ∧ F i*(x i)^2 ≤ E*(oracleScale H ε (x i))^2) ∧
  (∀ i, ∀ j : ℝ, D ≤ j →
    ν i {z | z ∈ S i ∧ d z ≤ j*priorScaleAt H ε (x i)} ≤
      a * ENNReal.ofReal ((m i)^2*exp (n*L*(j*priorScaleAt H ε (x i))^2))) ∧
  (∀ i, ∀ y, ∀ b ∈ S i, ∀ z ∈ S i, e b z ≤ u y b + u y z) ∧
  (∀ i, ∀ v ≥ x i, ∃ C : Finset Y, (C.card:ℝ) ≤ exp (F i*(n*(x i)^2)) ∧
    StrictNet {z | z ∈ S i ∧ d z ≤ 2*v} u (min (v/3) (3*ξ i*v/4)) C) ∧
  ∀ i, ∀ v ≥ x i, ∀ b ∈ S i, v ≤ d b →
    Testable P Q {z | z ∈ S i ∧ e b z < ξ i*v}
      (ENNReal.ofReal (m i*exp (-(n*K)*v^2)))
      (ENNReal.ofReal ((m i)⁻¹*exp (-(n*K)*v^2)))

theorem adaptive_oracle_contraction {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Θ I Y : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, Countable (I n)]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (Θ n) (Fin n → X)]
    {prior : ∀ n, Measure (Θ n)} [∀ n, IsFiniteMeasure (prior n)]
    {q : ∀ n, Kernel (Θ n) X} [∀ n, IsMarkovKernel (q n)]
    {Q : ∀ n, Kernel (Θ n) (Fin n → X)} [∀ n, IsMarkovKernel (Q n)]
    {R : ∀ n, Kernel (Fin n → X) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (Q n) (R n))
    (hQ : ∀ n θ, Q n θ = sampleLaw (q n θ) n)
    {H D M E K L : ℝ} (hH : 1 ≤ H) (hD : 2 < D) (hM : D < M)
    (hE : 0 ≤ E) (hL : 0 ≤ L)
    (h₁ : E+1 < K*M^2/D^2) (h₂ : 3 < M^2*H*(K-2*L))
    {ν : ∀ n, I n → Measure (Θ n)} {S : ∀ n, I n → Set (Θ n)}
    {d : ∀ n, Θ n → ℝ} (hd : ∀ n, Measurable (d n))
    {x : ∀ n, I n → ℝ} {ε : ℕ → ℝ} {a : ℕ → ℝ≥0∞} {W : ∀ n, Set (Θ n)}
    (ht : Tendsto (fun n : ℕ => n*(ε n)^2) atTop atTop)
    (hw : ∀ᶠ n in atTop, MeasurableSet (W n) ∧ 0 < a n ∧ a n ≤ prior n (W n) ∧
      ∀ θ ∈ W n, kl P (q n θ) ≤ ENNReal.ofReal ((ε n)^2) ∧
        logMoment P (q n θ) 2 ≤ ENNReal.ofReal ((ε n)^2))
    (hu : Tendsto (fun n => ENNReal.ofReal (exp (2*(n*(ε n)^2))) *
      ((∑' i, ν n i (S n i)ᶜ)/a n)) atTop (𝓝 0))
    (hv : Tendsto (fun n => ENNReal.ofReal (exp (2*(n*(ε n)^2))) *
      ((∑' i, if √H*ε n < x n i then ν n i {θ | θ ∈ S n i ∧ d n θ ≤ M*x n i} else 0)/a n))
      atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, ∃ (e : Θ n → Θ n → ℝ) (u : Y n → Θ n → ℝ) (m F ξ : I n → ℝ),
      OracleRow n (sampleLaw P n) (Q n) (prior n) (ν n) (S n) (d n) (x n)
        (ε n) H D E K L (a n) e u m F ξ) :
    Tendsto (fun n => ∫⁻ z, R n z {θ | M*√H*ε n ≤ d n θ} ∂sampleLaw P n) atTop (𝓝 0) ∧
      Rejects atTop (sampleLaw P) R (fun n => {θ | M*√H*ε n ≤ d n θ}) := by
  let B := fun n i => oracleResidual (S n i) (d n) M H (ε n) (x n i)
  have hr := oracleMargin_pos hE hD h₁ h₂
  have ha : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ prior n (W n) ∧ prior n (W n) ≠ ∞ :=
    hw.mono fun _ h => ⟨h.2.1,h.2.2.1,measure_ne_top _ _⟩
  have hb := tendsto_oracle_charge_zero (t := fun n => n*(ε n)^2)
    (u := fun n => ∑' i, ν n i (S n i)ᶜ)
    (v := fun n => ∑' i, if √H*ε n < x n i then
      ν n i {θ | θ ∈ S n i ∧ d n θ ≤ M*x n i} else 0) ha hu hv
  refine tendsto_adaptive_iid (Y := Y) (W := W) (ν := ν) (B := B) (v := fun n => (ε n)^2)
    hR hQ (fun n => measurableSet_le measurable_const (hd n)) ht
    (ht.const_mul_atTop hr) ?_ ?_ ?_
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
      (fun n => mul_le_mul' le_rfl
        (tsum_measure_oracleResidual_le (ν n) (S n) (d n) M H (ε n) (x n)))
  · exact hw.mono fun n h => ⟨sq_nonneg _,h.1,h.2.1.trans_le h.2.2.1,h.2.2.2⟩
  filter_upwards [hm,hw] with n hn h
  obtain ⟨e,u,m,F,ξ,hprior,hε,hS,hx,hp,hs,hF,hh,htri,hnet,hT⟩ := hn
  refine ⟨S n,d n,e,u,fun i => M*oracleScale H (ε n) (x n i),m,
    fun i => F i*(n*(x n i)^2),fun _ => n*K,fun _ => n*L,ξ,?_⟩
  exact modelCovers_setOf_le_sqrt_mul hH hD hM hE hL hε h₁ h₂ hprior (W n) hS (hd n) e u hx hp hs hF
    (fun i j hj => (hh i j hj).trans (mul_le_mul' h.2.2.1 le_rfl)) htri hnet hT

end NonparametricBayes
