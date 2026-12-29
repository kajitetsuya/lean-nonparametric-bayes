/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.BoundedSelection

/-! # Fixed slack and the parametric oracle scale
GV (2017), Theorem 10.7, pp. 277–278, and Theorem 10.25,
p. 301. A sufficiently large fixed model multiplier can fund
any fixed slack in the evidence and testing inequalities.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Θ X I Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

theorem eventual_oracle_multiplier {E K L t : ℝ} (hL : 0 ≤ L) (hk : 2*L < K) :
    ∀ᶠ M : ℝ in atTop, E+3*t ≤ K*M^2 ∧ 5*t ≤ (K-2*L)*M^2 := by
  have ht := tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)
  exact ((ht.const_mul_atTop (by linarith : 0 < K)).eventually
    (eventually_ge_atTop (E+3*t))).and ((ht.const_mul_atTop (sub_pos.mpr hk)).eventually
    (eventually_ge_atTop (5*t)))

theorem modelCovers_oracleResidual {P : Measure X} {Q : Kernel Θ X} {prior : Measure Θ}
    {n : ℕ} {H M D K L E ε : ℝ} (hH : 1 ≤ H) (hD : 2 < D) (hM : D < M)
    (hL : 0 ≤ L) (hε : 0 < ε) {t : ℝ} (ht₀ : 0 < t)
    (hi : 1 ≤ n*ε^2) (h₁ : E+3*t ≤ K*M^2) (h₂ : 5*t ≤ (K-2*L)*M^2)
    {A : Set Θ}
    {ν : I → Measure Θ} (hprior : prior = Measure.sum ν) (W : Set Θ)
    {S : I → Set Θ} (hS : ∀ i, MeasurableSet (S i))
    {d : Θ → ℝ} (hd : Measurable d) (e : Θ → Θ → ℝ) (u : Y → Θ → ℝ)
    {x m F ξ : I → ℝ} (hx : ∀ i, 0 < x i) (hm : ∀ i, 0 < m i)
    (hs : ∑' i, ENNReal.ofReal (m i) ≤ ENNReal.ofReal (exp t))
    (hsep : ∀ i, ∀ θ ∈ A, θ ∈ S i → x i ≤ √H*ε → M*√H*ε ≤ d θ)
    (hF : ∀ i, 0 ≤ F i ∧ F i*(x i)^2 ≤ E*(oracleScale H ε (x i))^2)
    (hp : ∀ i, ∀ j : ℝ, D ≤ j →
      ν i {z | z ∈ S i ∧ d z ≤ j*priorScaleAt H ε (x i)} ≤
        prior W * ENNReal.ofReal ((m i)^2*exp (n*L*(j*priorScaleAt H ε (x i))^2)))
    (htri : ∀ i, ∀ y, ∀ a ∈ S i, ∀ z ∈ S i, e a z ≤ u y a + u y z)
    (hnet : ∀ i, ∀ v ≥ x i, ∃ C : Finset Y, (C.card:ℝ) ≤ exp (F i*(n*(x i)^2)) ∧
      StrictNet {z | z ∈ S i ∧ d z ≤ 2*v} u (min (v/3) (3*ξ i*v/4)) C)
    (ht : ∀ i, ∀ v ≥ x i, ∀ a ∈ S i, v ≤ d a →
      Testable P Q {z | z ∈ S i ∧ e a z < ξ i*v}
        (ENNReal.ofReal (m i*exp (-(n*K)*v^2)))
        (ENNReal.ofReal ((m i)⁻¹*exp (-(n*K)*v^2)))) :
    ModelCovers P Q prior A W ν
      (fun i => oracleResidual (S i) d M H ε (x i)) S d e u
      (fun i => M*oracleScale H ε (x i)) m (fun i => F i*(n*(x i)^2))
      (fun _ => n*K) (fun _ => n*L) ξ t t := by
  have hm' : 1 < M := by linarith
  have hw (i) : x i ≤ M*oracleScale H ε (x i) :=
    (le_mul_of_one_le_left (hx i).le hm'.le).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))

  refine ⟨hprior,hd,hS,fun i => measurableSet_oracleResidual (hS i) hd _ _ _ _,
    fun i θ hθ => modelSelection_cover θ (hsep i θ hθ),fun i => (hx i).trans_le (hw i),hm,hs,
    ?_,?_,htri,?_,fun i v hv => ht i v ((hw i).trans hv)⟩
  · intro i
    refine ⟨mul_nonneg (hF i).1 (by positivity),by positivity,?_,?_⟩
    · have hh := sq_le_oracleScale_sq hH hε (x i)
      have hv := hi.trans (mul_le_mul_of_nonneg_left (hh.1.trans hh.2) (Nat.cast_nonneg _))
      have hu := mul_le_mul_of_nonneg_left (hF i).2 (Nat.cast_nonneg (α := ℝ) n)
      have hx' := mul_le_mul_of_nonneg_right h₁
        (show 0 ≤ (n:ℝ)*(oracleScale H ε (x i))^2 by positivity)
      linarith [mul_le_mul_of_nonneg_left hv ht₀.le]
    have hh := sq_le_oracleScale_sq hH hε (x i)
    have hv := hi.trans (mul_le_mul_of_nonneg_left (hh.1.trans hh.2) (Nat.cast_nonneg _))
    have hu := mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (n:ℝ)*(oracleScale H ε (x i))^2 by positivity)
    linarith [mul_le_mul_of_nonneg_left hv ht₀.le]
  · intro i v hv
    obtain ⟨hy,hy'⟩ := priorScaleAt_pos_and_priorScaleAt_le_oracleScale hH hε (hx i)
    have hj : D ≤ v/priorScaleAt H ε (x i) := by
      rw [le_div_iff₀ hy]
      exact (mul_le_mul hM.le hy' hy.le (by linarith)).trans hv
    simpa only [div_mul_cancel₀ _ hy.ne'] using hp i _ hj
  intro i v hv
  have hmul := mul_le_mul_of_nonneg_left (le_max_right (√H*ε) (x i))
    (show 0 ≤ M by linarith)
  have hi : x i ≤ (2/3)*v := by
    unfold oracleScale at hv
    nlinarith [hx i,mul_lt_mul_of_pos_right (hD.trans hM) (hx i)]
  obtain ⟨C,hN,hn⟩ := hnet i _ hi
  refine ⟨C,hN,?_⟩
  intro θ hθ
  obtain ⟨z,hz,hz'⟩ := hn θ ⟨hθ.1,by linarith [hθ.2]⟩
  exact ⟨z,hz,by linarith [(lt_min_iff.mp hz').2]⟩

end NonparametricBayes
