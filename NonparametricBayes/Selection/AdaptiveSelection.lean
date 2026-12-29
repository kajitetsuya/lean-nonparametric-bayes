/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.OracleLimit

/-! # Tagged model selection under adaptive testing conditions
GV (2017), Theorem 10.25, p. 301. A single bad event can
include all larger labels and all well-separated smaller
labels. Overlapping observable families are permitted when
the model is a tag of the parameter.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem modelSelection_cover {Θ : Type*} {S : Set Θ} {d : Θ → ℝ} {M H ε x : ℝ}
    (θ : Θ) (h : θ ∈ S → x ≤ √H*ε → M*√H*ε ≤ d θ)
    (hb : θ ∉ oracleResidual S d M H ε x) :
    θ ∈ S ∧ M*oracleScale H ε x ≤ d θ := by
  have hs : θ ∈ S := Classical.byContradiction fun hn => hb (Or.inl hn)
  rcases le_or_gt x (√H*ε) with hx|hx
  · exact oracleResidual_cover S d M H ε x θ (h hs hx) hb
  rw [oracleResidual,ite_eq_left hx] at hb
  rw [oracleScale,max_eq_right hx.le]
  exact ⟨hs,le_of_lt (lt_of_not_ge fun hu => hb (Or.inr ⟨hs,hu⟩))⟩

theorem tendsto_adaptive_selection {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P]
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
    {A : ∀ n, Set (Θ n)} (hA : ∀ n, MeasurableSet (A n))
    (hsep : ∀ᶠ n in atTop, ∀ i, ∀ θ ∈ A n, θ ∈ S n i →
      x n i ≤ √H*ε n → M*√H*ε n ≤ d n θ)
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
    Tendsto (fun n => ∫⁻ z, R n z (A n) ∂sampleLaw P n) atTop (𝓝 0) ∧
      Rejects atTop (sampleLaw P) R A := by
  let B := fun n i => oracleResidual (S n i) (d n) M H (ε n) (x n i)
  have hr := oracleMargin_pos hE hD h₁ h₂
  have ha : ∀ᶠ n in atTop, 0 < a n ∧ a n ≤ prior n (W n) ∧ prior n (W n) ≠ ∞ :=
    hw.mono fun _ h => ⟨h.2.1,h.2.2.1,measure_ne_top _ _⟩
  have hb := tendsto_oracle_charge_zero (t := fun n => n*(ε n)^2)
    (u := fun n => ∑' i, ν n i (S n i)ᶜ)
    (v := fun n => ∑' i, if √H*ε n < x n i then
      ν n i {θ | θ ∈ S n i ∧ d n θ ≤ M*x n i} else 0) ha hu hv
  refine tendsto_adaptive_iid (Y := Y) (W := W) (ν := ν) (B := B) (v := fun n => (ε n)^2)
    hR hQ hA ht
    (ht.const_mul_atTop hr) ?_ ?_ ?_
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
      (fun n => mul_le_mul' le_rfl
        (tsum_measure_oracleResidual_le (ν n) (S n) (d n) M H (ε n) (x n)))
  · exact hw.mono fun n h => ⟨sq_nonneg _,h.1,h.2.1.trans_le h.2.2.1,h.2.2.2⟩
  filter_upwards [hm,hw,hsep] with n hn h hsel
  obtain ⟨e,u,m,F,ξ,hprior,hε,hS,hx,hp,hs,hF,hh,htri,hnet,hT⟩ := hn
  refine ⟨S n,d n,e,u,fun i => M*oracleScale H (ε n) (x n i),m,
    fun i => F i*(n*(x n i)^2),fun _ => n*K,fun _ => n*L,ξ,?_⟩
  have htst :=
      modelCovers_setOf_le_sqrt_mul hH hD hM hE hL hε h₁ h₂ hprior (W n) hS (hd n) e u hx hp hs hF
    (fun i j hj => (hh i j hj).trans (mul_le_mul' h.2.2.1 le_rfl)) htri hnet hT
  obtain ⟨he,hmeas,hS',hB,_,hw',hm',ha',hE',hp',htri',hnet',hT'⟩ := htst
  exact ⟨he,hmeas,hS',hB,fun i θ hθ => modelSelection_cover θ (hsel i θ hθ),
    hw',hm',ha',hE',hp',htri',hnet',hT'⟩

end NonparametricBayes
