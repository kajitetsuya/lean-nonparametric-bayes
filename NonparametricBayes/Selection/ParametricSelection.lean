/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.ParametricCover

/-! # Parametric-rate exclusion of model labels
GV (2017), Theorem 10.25, p. 301, under the parametric
scale of Theorem 10.7, pp. 277–278. The comparison is with
each sufficiently large fixed multiplier. This allows any
diverging multiplier in the separation of smaller models.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

def SelectionRow {Θ X I Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (n : ℕ) (P : Measure X) (Q : Kernel Θ X) (prior : Measure Θ)
    (ν : I → Measure Θ) (S : I → Set Θ)
    (d : Θ → ℝ) (x : I → ℝ) (ε H D E K L B : ℝ) (a : ℝ≥0∞)
    (e : Θ → Θ → ℝ) (u : Y → Θ → ℝ) (m F ξ : I → ℝ) :=
  prior = Measure.sum ν ∧ 0 < ε ∧ (∀ i, MeasurableSet (S i)) ∧
  (∀ i, 0 < x i) ∧ (∀ i, 0 < m i) ∧
  (∑' i, ENNReal.ofReal (m i)) ≤ ENNReal.ofReal (exp B) ∧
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

theorem tendsto_parametric_selection {X Θ I Y : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Θ n)] [∀ n, Countable (I n)]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (Θ n) (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {prior : ∀ n, Measure (Θ n)} [∀ n, IsFiniteMeasure (prior n)]
    {Q : ∀ n, Kernel (Θ n) (X n)} [∀ n, IsMarkovKernel (Q n)]
    {R : ∀ n, Kernel (X n) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (Q n) (R n))
    {H D E K L B : ℝ} (hH : 1 ≤ H) (hD : 2 < D) (hL : 0 ≤ L) (hK : 2*L < K)
    {ν : ∀ n, I n → Measure (Θ n)} {S : ∀ n, I n → Set (Θ n)}
    {d : ∀ n, Θ n → ℝ} (hd : ∀ n, Measurable (d n))
    {x : ∀ n, I n → ℝ} {ε : ℕ → ℝ} {W A : ∀ n, Set (Θ n)} (hA : ∀ n, MeasurableSet (A n))
    (hi : ∀ᶠ n in atTop, 1 ≤ n*(ε n)^2)
    (hw : ∀ᶠ n in atTop, MeasurableSet (W n) ∧ 0 < prior n (W n) ∧
      ∀ θ ∈ W n, FiniteKL (P n) (Q n θ) ∧ (kl (P n) (Q n θ)).toReal ≤ 1)
    (hsep : ∀ᶠ M : ℝ in atTop, ∀ᶠ n in atTop, ∀ i, ∀ θ ∈ A n, θ ∈ S n i →
      x n i ≤ √H*ε n → M*√H*ε n ≤ d n θ)
    (hb : ∀ᶠ M : ℝ in atTop, Tendsto
      (fun n => (∑' i, ν n i (oracleResidual (S n i) (d n) M H (ε n) (x n i))) /
        prior n (W n)) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, ∃ (e : Θ n → Θ n → ℝ) (u : Y n → Θ n → ℝ) (m F ξ : I n → ℝ),
      SelectionRow n (P n) (Q n) (prior n) (ν n) (S n) (d n) (x n)
        (ε n) H D E K L B (prior n (W n)) e u m F ξ) :
    Tendsto (fun n => ∫⁻ z, R n z (A n) ∂P n) atTop (𝓝 0) ∧ Rejects atTop P R A := by
  refine tendsto_oracle_selection (I := I) hR hA hw ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop B] with t ht htB
  obtain ⟨M,hM,⟨h₁,h₂⟩,h₃,h₄⟩ := ((eventually_gt_atTop D).and
    ((eventual_oracle_multiplier (E := E) (t := t) hL hK).and (hsep.and hb))).exists
  have hz := ENNReal.Tendsto.mul (tendsto_const_nhds
    (x := (2:ℝ≥0∞)*ENNReal.ofReal (exp (2*t)))) (Or.inr ENNReal.zero_ne_top)
    h₄ (Or.inr (by finiteness))
  rw [mul_zero] at hz
  filter_upwards [hw,hi,hm,h₃,hz.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1/t)))] with n hn hin hrow hsn hzn
  obtain ⟨e,u,m,F,ξ,hprior,hε,hS,hx,hp,hs,hF,hh,htri,hnet,hT⟩ := hrow
  have hs' := hs.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr htB))
  have hc := modelCovers_oracleResidual hH hD hM hL hε ht hin h₁ h₂ hprior (W n) hS
    (hd n) e u hx hp hs' hsn hF hh htri hnet hT
  refine ⟨ν n,fun i => oracleResidual (S n i) (d n) M H (ε n) (x n i),
    fun i => modelBand (S n i) (d n) (M*oracleScale H (ε n) (x n i)),m,
    fun i => F i*(n*(x n i)^2),
    fun i => n*K*(M*oracleScale H (ε n) (x n i))^2,
    fun i => n*L*(M*oracleScale H (ε n) (x n i))^2,hc.adaptiveLayers_modelBand,?_⟩
  rw [inv_witnessBudget_mul_eq hn.2.1 (measure_ne_top _ _),← mul_assoc]
  exact le_of_lt hzn

end NonparametricBayes
