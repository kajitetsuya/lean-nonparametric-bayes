/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.TiltGeometry
public import NonparametricBayes.Series.ExponentialKernel

/-! # Contraction for stable exponential series
GV (2017), Theorem 9.1, pp. 234–237. A general form using
prior volume growth and approximation in squared mean. Both
the parameter and observation spaces can vary with the row.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem exists_stable_budget (M D B : ℝ) (hd : 0 ≤ D) (hb : 0 ≤ B) :
    ∃ U A : ℝ, 1 ≤ U ∧ 1 ≤ A ∧ exp (4*M)*D ≤ U^2 ∧ D*(4*exp (2*M)) ≤ U^2 ∧
      4*exp (4*M)*D ≤ A ∧
      ∀ {C x : ℝ} {d : ℕ}, 0 ≤ C → 0 ≤ x → C ≤ exp (B*x) → (d:ℝ) ≤ B*x →
        C*(1+8*(4*U^2*(2+U)))^d ≤ exp (A*x) ∧ (d:ℝ) ≤ A*x := by
  let U := 1 + exp (4*M)*D + D*(4*exp (2*M))
  let L := 8*(4*U^2*(2+U))
  let A := 1 + 4*exp (4*M)*D + B + B*L
  have hu : 1 ≤ U := by
    unfold U
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hl : 0 ≤ L := by unfold L U; positivity
  have ha : B+B*L ≤ A := by unfold A; linarith [show 0 ≤ 4*exp (4*M)*D by positivity]
  have ha' : B ≤ A := (le_add_of_nonneg_right (mul_nonneg hb hl)).trans ha
  have hu' : U ≤ U^2 := by nlinarith
  refine ⟨U,A,hu,?_,?_,?_,?_,?_⟩
  · unfold A
    linarith [mul_nonneg hb hl,show 0 ≤ 4*exp (4*M)*D by positivity]
  · exact le_trans (by unfold U; linarith [show 0 ≤ D*(4*exp (2*M)) by positivity]) hu'
  · exact le_trans (by unfold U; linarith [show 0 ≤ exp (4*M)*D by positivity]) hu'
  · unfold A
    linarith [mul_nonneg hb hl]
  intro C x d _ hx hc he
  refine ⟨?_,he.trans (mul_le_mul_of_nonneg_right ha' hx)⟩
  have ht : 1+L ≤ exp L := by rw [add_comm];exact add_one_le_exp _
  calc
    C*(1+L)^d ≤ exp (B*x)*(exp L)^d :=
      mul_le_mul hc (pow_le_pow_left₀ (by positivity) ht _) (by positivity) (by positivity)
    _ = exp (B*x + d*L) := by rw [exp_add,exp_natCast_mul]
    _ ≤ exp (A*x) := exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right he hl,mul_le_mul_of_nonneg_right ha hx])

theorem contracts_stable_series {ι : Type*} {l : Filter ι}
    {E X : ι → Type*} [∀ i, PseudoMetricSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, OpensMeasurableSpace (E i)]
    [∀ i, MeasurableSpace (X i)] {n : ι → ℕ}
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (E i) (Fin (n i) → X i)]
    {P μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (μ i)]
    {prior : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (prior i)]
    {K : ∀ i, Kernel (E i) (Fin (n i) → X i)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (Fin (n i) → X i) (E i)} [∀ i, IsMarkovKernel (R i)]
    (hR : ∀ i, IsPosterior (prior i) (K i) (R i))
    (F : ∀ i, E i → X i → ℝ) (hm : ∀ i, Measurable (Function.uncurry (F i)))
    (hf : ∀ i θ, ∃ m : ℝ, ∀ᵐ x ∂μ i, |F i θ x| ≤ m)
    (S : ∀ i, Set (E i)) (hS : ∀ i, MeasurableSet (S i))
    {M D B b : ℝ} (hd : 0 ≤ D) (hb : 0 ≤ B) (hb' : 0 < b) {r : ι → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i) (hv : ∀ᶠ i in l, b ≤ n i*r i^2)
    (hp : ∀ i, P i ≪ μ i)
    (h : ∀ᶠ i in l, prior i (S i)ᶜ = 0 ∧
      (∀ θ ∈ S i, K i θ = sampleLaw (exponentialLaw (μ i) (F i θ)) (n i)) ∧
      (∀ θ ∈ S i, ∀ᵐ x ∂μ i, |F i θ x| ≤ M) ∧
      (∃ σ : ℝ, 0 < σ ∧ StableLogFamily (μ i) (F i) (S i) D σ) ∧
      (∃ (z : E i) (f : X i → ℝ), z ∈ S i ∧ BoundedTilt (μ i) (P i) f M ∧
        squareEnergy (μ i) (fun x => f x-F i z x) ≤ ENNReal.ofReal (D*r i^2)) ∧
      ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ BallGrowth (prior i) (S i) C d ∧
        C ≤ exp (B*(n i*r i^2)) ∧ (d:ℝ) ≤ B*(n i*r i^2)) :
    Contracts l (fun i => sampleLaw (P i) (n i)) R
      (fun i θ => ENNReal.ofReal √(hellingerSq (P i) (exponentialLaw (μ i) (F i θ))).toReal)
      (fun i => ENNReal.ofReal (r i)) := by
  obtain ⟨U,A,hu,ha,hu₁,hu₂,ht,he⟩ := exists_stable_budget M D B hd hb
  let q := fun i θ => exponentialLaw (μ i) (F i θ)
  have hm' (i : ι) (θ : E i) : Measurable (F i θ) := (hm i).comp measurable_prodMk_left
  have hi : ∀ i θ, IsProbabilityMeasure (q i θ) := by
    intro i θ
    obtain ⟨m,hm₀⟩ := hf i θ
    exact (logPartition_bound (hm' i θ) hm₀).1
  refine contracts_local_geometry hR q (fun i θ => √(hellingerSq (P i) (q i θ)).toReal)
    (fun i => measurable_exponential_hellinger (hp i) (hm i) (hf i)) S hS
    (zero_lt_one.trans_le ha) hb' hr ?_ hp ?_
  · exact hv.mono fun i hi' => hi'.trans (le_mul_of_one_le_left (by positivity) ha)
  filter_upwards [h,hr] with i h₀ hr₀
  obtain ⟨hprior,hK,hM,⟨σ,hs,hg⟩,⟨z,f,hz,hf₀,hz'⟩,C,d,hc,hg',hc',hd'⟩ := h₀
  have hq (θ : E i) (hθ : θ ∈ S i) : BoundedTilt (μ i) (q i θ) (F i θ) M :=
    (logPartition_bound (hm' i θ) (hM θ hθ)).2
  obtain ⟨he₁,he₂⟩ := he hc (by positivity) hc' hd'
  exact ⟨hprior,hK,fun θ hθ => (hq θ hθ).absolutelyContinuous,
      hg.localGeometry hf₀ hq hu hd hs hr₀ hu₁ hu₂
    hz hz' hc hg' he₁ he₂ (mul_le_mul_of_nonneg_right ht (sq_nonneg _))⟩

end NonparametricBayes
