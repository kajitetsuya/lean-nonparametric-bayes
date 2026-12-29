/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.OracleLimit

/-! # Adaptive contraction for rows of independent observations
GV (2017), Theorem 10.3 and Remark 10.4, pp. 273–276. The truth, the sample space, and the number of observations may change
along any filter. A generalization of `tendsto_adaptive_iid` and `adaptive_oracle_contraction`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes

open Hellinger

theorem tendsto_adaptive_iid_rows {ι : Type*} {l : Filter ι} {k : ι → ℕ} {X : ι → Type*}
    [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {Θ I Y : ι → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, Countable (I n)]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (Θ n) (Fin (k n) → X n)]
    {prior : ∀ n, Measure (Θ n)} [∀ n, IsFiniteMeasure (prior n)]
    {q : ∀ n, Kernel (Θ n) (X n)} [∀ n, IsMarkovKernel (q n)]
    {K : ∀ n, Kernel (Θ n) (Fin (k n) → X n)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin (k n) → X n) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (K n) (R n))
    (hK : ∀ n θ, K n θ = sampleLaw (q n θ) (k n))
    {A W : ∀ n, Set (Θ n)} (hA : ∀ n, MeasurableSet (A n))
    {ν : ∀ n, I n → Measure (Θ n)} {B : ∀ n, I n → Set (Θ n)}
    {v r : ι → ℝ} (ht : Tendsto (fun n => k n*v n) l atTop)
    (hr : Tendsto r l atTop)
    (hb : Tendsto (fun n => (witnessBudget (k n*v n) (prior n (W n)))⁻¹ *
      ∑' i, ν n i (B n i)) l (𝓝 0))
    (hw : ∀ᶠ n in l, 0 ≤ v n ∧ MeasurableSet (W n) ∧ 0 < prior n (W n) ∧
      ∀ θ ∈ W n, kl (P n) (q n θ) ≤ ENNReal.ofReal (v n) ∧
        logMoment (P n) (q n θ) 2 ≤ ENNReal.ofReal (v n))
    (hm : ∀ᶠ n in l, ∃ (S : I n → Set (Θ n)) (d : Θ n → ℝ)
      (e : Θ n → Θ n → ℝ) (u : Y n → Θ n → ℝ) (w m E T L ξ : I n → ℝ),
      ModelCovers (sampleLaw (P n) (k n)) (K n) (prior n) (A n) (W n) (ν n) (B n)
        S d e u w m E T L ξ (k n*v n) (r n)) :
    Tendsto (fun n => ∫⁻ x, R n x (A n) ∂sampleLaw (P n) (k n)) l (𝓝 0) ∧
      Rejects l (fun n => sampleLaw (P n) (k n)) R A := by
  suffices h : Tendsto (fun n => ∫⁻ x, R n x (A n) ∂sampleLaw (P n) (k n)) l (𝓝 0) from
    ⟨h,rejects_of_mean hA h⟩
  have he := tendsto_adaptiveRisk (w := fun n => prior n (W n))
    (u := fun n => ∑' i, ν n i (B n i)) ht hr hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hw,hm,ht.eventually (eventually_gt_atTop 0),
    hr.eventually (eventually_ge_atTop 0)] with n h₀ h₁ h₂ h₃
  obtain ⟨hv,hW,hp,hkl⟩ := h₀
  obtain ⟨S,d,e,u,w,m,E,T,L,ξ,hn⟩ := h₁
  exact (hR n).lintegral_sampleLaw_le_adaptiveRisk (hK n) (hA n) hW hp hv h₂ h₃ hkl hn

theorem tendsto_oracle_charge_filter {ι : Type*} {l : Filter ι} {t : ι → ℝ} {u v a w : ι → ℝ≥0∞}
    (hw : ∀ᶠ n in l, 0 < a n ∧ a n ≤ w n ∧ w n ≠ ∞)
    (hu : Tendsto (fun n => ENNReal.ofReal (exp (2*t n)) * (u n/a n)) l (𝓝 0))
    (hv : Tendsto (fun n => ENNReal.ofReal (exp (2*t n)) * (v n/a n)) l (𝓝 0)) :
    Tendsto (fun n => (witnessBudget (t n) (w n))⁻¹*(u n+v n)) l (𝓝 0) := by
  have ht := hu.add hv
  rw [zero_add] at ht
  have hh := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (2:ℝ≥0∞)))
    (Or.inl (by norm_num)) ht (Or.inr (by finiteness))
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hw] with n hn
  rw [inv_witnessBudget_mul_eq (hn.1.trans_le hn.2.1) hn.2.2,← mul_add]
  refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
  simp only [div_eq_mul_inv,← add_mul]
  exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr hn.2.1)

theorem tendsto_oracle_rows {ι : Type*} {l : Filter ι} {k : ι → ℕ} {X : ι → Type*}
    [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)] {Θ I Y : ι → Type*} [∀ n, MeasurableSpace (Θ n)] [∀ n, Countable (I n)]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (Θ n) (Fin (k n) → X n)]
    {prior : ∀ n, Measure (Θ n)} [∀ n, IsFiniteMeasure (prior n)]
    {q : ∀ n, Kernel (Θ n) (X n)} [∀ n, IsMarkovKernel (q n)]
    {Q : ∀ n, Kernel (Θ n) (Fin (k n) → X n)} [∀ n, IsMarkovKernel (Q n)]
    {R : ∀ n, Kernel (Fin (k n) → X n) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (Q n) (R n))
    (hQ : ∀ n θ, Q n θ = sampleLaw (q n θ) (k n))
    {H D M E K L : ℝ} (hH : 1 ≤ H) (hD : 2 < D) (hM : D < M)
    (hE : 0 ≤ E) (hL : 0 ≤ L)
    (h₁ : E+1 < K*M^2/D^2) (h₂ : 3 < M^2*H*(K-2*L))
    {ν : ∀ n, I n → Measure (Θ n)} {S : ∀ n, I n → Set (Θ n)}
    {d : ∀ n, Θ n → ℝ} (hd : ∀ n, Measurable (d n))
    {x : ∀ n, I n → ℝ} {ε : ι → ℝ} {a : ι → ℝ≥0∞} {W : ∀ n, Set (Θ n)}
    (ht : Tendsto (fun n => k n*(ε n)^2) l atTop)
    (hw : ∀ᶠ n in l, MeasurableSet (W n) ∧ 0 < a n ∧ a n ≤ prior n (W n) ∧
      ∀ θ ∈ W n, kl (P n) (q n θ) ≤ ENNReal.ofReal ((ε n)^2) ∧
        logMoment (P n) (q n θ) 2 ≤ ENNReal.ofReal ((ε n)^2))
    (hu : Tendsto (fun n => ENNReal.ofReal (exp (2*(k n*(ε n)^2))) *
      ((∑' i, ν n i (S n i)ᶜ)/a n)) l (𝓝 0))
    (hv : Tendsto (fun n => ENNReal.ofReal (exp (2*(k n*(ε n)^2))) *
      ((∑' i, if √H*ε n < x n i then ν n i {θ | θ ∈ S n i ∧ d n θ ≤ M*x n i} else 0)/a n))
      l (𝓝 0))
    (hm : ∀ᶠ n in l, ∃ (e : Θ n → Θ n → ℝ) (u : Y n → Θ n → ℝ) (m F ξ : I n → ℝ),
      OracleRow (k n) (sampleLaw (P n) (k n)) (Q n) (prior n) (ν n) (S n) (d n) (x n)
        (ε n) H D E K L (a n) e u m F ξ) :
    Tendsto (fun n => ∫⁻ z, R n z {θ | M*√H*ε n ≤ d n θ} ∂sampleLaw (P n) (k n)) l (𝓝 0) ∧
      Rejects l (fun n => sampleLaw (P n) (k n)) R (fun n => {θ | M*√H*ε n ≤ d n θ}) := by
  let B := fun n i => oracleResidual (S n i) (d n) M H (ε n) (x n i)
  have hr := oracleMargin_pos hE hD h₁ h₂
  have ha : ∀ᶠ n in l, 0 < a n ∧ a n ≤ prior n (W n) ∧ prior n (W n) ≠ ∞ :=
    hw.mono fun _ h => ⟨h.2.1,h.2.2.1,measure_ne_top _ _⟩
  have hb := tendsto_oracle_charge_filter (t := fun n => k n*(ε n)^2)
    (u := fun n => ∑' i, ν n i (S n i)ᶜ)
    (v := fun n => ∑' i, if √H*ε n < x n i then
      ν n i {θ | θ ∈ S n i ∧ d n θ ≤ M*x n i} else 0) ha hu hv
  refine tendsto_adaptive_iid_rows (Y := Y) (W := W) (ν := ν) (B := B) (v := fun n => (ε n)^2)
    hR hQ (fun n => measurableSet_le measurable_const (hd n)) ht
    (ht.const_mul_atTop hr) ?_ ?_ ?_
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
      (fun n => mul_le_mul' le_rfl
        (tsum_measure_oracleResidual_le (ν n) (S n) (d n) M H (ε n) (x n)))
  · exact hw.mono fun n h => ⟨sq_nonneg _,h.1,h.2.1.trans_le h.2.2.1,h.2.2.2⟩
  filter_upwards [hm,hw] with n hn h
  obtain ⟨e,u,m,F,ξ,hprior,hε,hS,hx,hp,hs,hF,hh,htri,hnet,hT⟩ := hn
  refine ⟨S n,d n,e,u,fun i => M*oracleScale H (ε n) (x n i),m,
    fun i => F i*(k n*(x n i)^2),fun _ => k n*K,fun _ => k n*L,ξ,?_⟩
  exact modelCovers_setOf_le_sqrt_mul hH hD hM hE hL hε h₁ h₂ hprior (W n) hS (hd n) e u hx hp hs hF
    (fun i j hj => (hh i j hj).trans (mul_le_mul' h.2.2.1 le_rfl)) htri hnet hT

end NonparametricBayes
