/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.OracleSplit

/-! # Oracle decomposition with testing-scale entropy
GV (2017), Theorem 10.3 and Remark 10.4, pp. 273–276.
Each residual consists of the sieve complement and, for the
more complex models, an inner ball of negligible prior mass.
The covering hypothesis has the radius justified by the test.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Θ X I Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

def oracleResidual (S : Set Θ) (d : Θ → ℝ) (M H ε x : ℝ) :=
  Sᶜ ∪ (if √H*ε < x then {θ | θ ∈ S ∧ d θ ≤ M*x} else ∅)

theorem measurableSet_oracleResidual {S : Set Θ} {d : Θ → ℝ} (hs : MeasurableSet S)
    (hd : Measurable d) (M H ε x : ℝ) : MeasurableSet (oracleResidual S d M H ε x) := by
  refine hs.compl.union ?_
  split
  · exact hs.inter (measurableSet_le hd measurable_const)
  exact MeasurableSet.empty

omit [MeasurableSpace Θ] in
theorem oracleResidual_cover (S : Set Θ) (d : Θ → ℝ) (M H ε x : ℝ)
    (θ : Θ) (hθ : M*√H*ε ≤ d θ) (ha : θ ∉ oracleResidual S d M H ε x) :
    θ ∈ S ∧ M*oracleScale H ε x ≤ d θ := by
  have hs : θ ∈ S := Classical.byContradiction fun h => ha (Or.inl h)
  refine ⟨hs,?_⟩
  by_cases hh : √H*ε < x
  · rw [oracleScale,max_eq_right hh.le]
    rw [oracleResidual,ite_eq_left hh] at ha
    exact le_of_lt (lt_of_not_ge fun hx => ha (Or.inr ⟨hs,hx⟩))
  rw [oracleScale,max_eq_left (not_lt.mp hh),← mul_assoc]
  exact hθ

theorem modelCovers_setOf_le_sqrt_mul {P : Measure X} {Q : Kernel Θ X} {prior : Measure Θ}
    {n : ℕ} {H M D K L E ε : ℝ} (hH : 1 ≤ H) (hD : 2 < D) (hM : D < M)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (hε : 0 < ε)
    (h₁ : E+1 < K*M^2/D^2) (h₂ : 3 < M^2*H*(K-2*L))
    {ν : I → Measure Θ} (hprior : prior = Measure.sum ν) (W : Set Θ)
    {S : I → Set Θ} (hS : ∀ i, MeasurableSet (S i))
    {d : Θ → ℝ} (hd : Measurable d) (e : Θ → Θ → ℝ) (u : Y → Θ → ℝ)
    {x m F ξ : I → ℝ} (hx : ∀ i, 0 < x i) (hm : ∀ i, 0 < m i)
    (hs : ∑' i, ENNReal.ofReal (m i) ≤ ENNReal.ofReal (exp (n*ε^2)))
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
    ModelCovers P Q prior {θ | M*√H*ε ≤ d θ} W ν
      (fun i => oracleResidual (S i) d M H ε (x i)) S d e u
      (fun i => M*oracleScale H ε (x i)) m (fun i => F i*(n*(x i)^2))
      (fun _ => n*K) (fun _ => n*L) ξ (n*ε^2) (oracleMargin K L M H E*(n*ε^2)) := by
  have hm' : 1 < M := by linarith
  have hw (i) : x i ≤ M*oracleScale H ε (x i) :=
    (le_mul_of_one_le_left (hx i).le hm'.le).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
  have hr := oracleMargin_pos hE hD h₁ h₂
  refine ⟨hprior,hd,hS,fun i => measurableSet_oracleResidual (hS i) hd _ _ _ _,
    fun i => oracleResidual_cover _ _ _ _ _ _,fun i => (hx i).trans_le (hw i),hm,hs,
    ?_,?_,htri,?_,fun i v hv => ht i v ((hw i).trans hv)⟩
  · intro i
    exact ⟨mul_nonneg (hF i).1 (by positivity),by positivity,
      sq_le_sq_oracleScale n hH hε hr (hF i).2,oracle_miss_margin_le n hH hε hr _⟩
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
