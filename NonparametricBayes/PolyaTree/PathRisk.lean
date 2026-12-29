/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SplitBias

/-! # Pathwise concentration from Dirichlet marginal updates
GV (2017), Theorem 7.16, pp. 175–176.
The result takes the marginal posterior formulas as input.
It requires only summable reciprocal shapes and a true density.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal
namespace NonparametricBayes

theorem summable_levelCharge {a : ℕ → ℝ} (hs : Summable (fun n => (a n)⁻¹))
    {e : List Bool → ℝ} {p t : List Bool → ℝ} (hp : BinaryFlow p t)
    (he : Summable (levelCharge univ p e)) :
    Summable (levelCharge univ p (fun l => 2*e l + (a l.length)⁻¹)) := by
  refine ((he.mul_left 2).add hs).congr fun n => ?_
  simp only [levelCharge,indicator_univ]
  rw [Finset.mul_sum]
  conv_lhs => rhs; rw [← one_mul (a n)⁻¹,← hp.sum_binaryLevel_eq_one n,Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l hl => by rw [mem_binaryLevel_iff_length_eq.mp hl];ring

theorem ae_tendsto_measure_setOf_le_tvDist_of_dirichlet_updates {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    (hp : P ≪ uniformPaths Bool)
    (Q : Ω → Measure (ℕ → Bool)) [∀ x, IsProbabilityMeasure (Q x)]
    {z : List Bool → Ω → Bool → ℝ} (hm : ∀ l, Measurable (z l))
    {a : ℕ → ℝ≥0} (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹))
    (V : ∀ n : ℕ, (Fin n → ℕ → Bool) → Measure Ω) [∀ n y, IsProbabilityMeasure (V n y)]
    (h : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ n : ℕ,
      (∀ᵐ u ∂V n (prefixSample n x), Q u ≪ uniformPaths Bool ∧
        BinaryFlow (binaryMass (Q u)) (fun l => z l u false)) ∧
      ∀ l, (V n (prefixSample n x)).map (z l) =
        dirichletLaw (updatedSplit a (prefixSample n x) l)) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ ε > 0,
      Tendsto (fun n => V n (prefixSample n x) {u | ε ≤ tvDist P (Q u)}) atTop (𝓝 0) := by
  let u := fun y l => z l y false
  have hu (l) : Measurable (fun y => u y l) := (measurable_pi_apply false).comp (hm l)
  have hv (j) : 0 < (a j:ℝ) := by exact_mod_cast ha j
  have ht : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => P), ∀ l, 0 < binaryMass P l →
      Tendsto (fun n => splitFluctuation P a x n l) atTop (𝓝 0) ∧
      Tendsto (fun n => splitInverseSize a x n l) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun l => ?_
    by_cases hl : 0 < binaryMass P l
    · exact (split_sampling_limit hl a).mono fun _ hx _ => hx
    exact ae_of_all _ fun _ hn => (hl hn).elim
  filter_upwards [h,ht,nodeEnvelope_summable P hv hs] with x hx ht' he
  let e := fun l => 2*nodeEnvelope P (fun j => a j) x l + (a l.length:ℝ)⁻¹
  have hen (l) : 0 ≤ e l :=
    add_nonneg (mul_nonneg (by norm_num) (nodeEnvelope_nonneg P hv x l)) (by positivity)
  refine tv_consistency_of_split_risk hp Q (fun n => V n (prefixSample n x)) hu
    (fun n => (hx n).1) ?_ (C := 2) ?_ hen
    (summable_levelCharge hs (binaryFlow_binaryMass P) he)
  · intro l hl
    obtain ⟨h1,h2⟩ := ht' l hl
    have hh := (((h2.const_mul (2*(a l.length:ℝ)*(binaryTransition P l-1/2))).sub h1).pow 2).add h2
    simp only [mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n =>
        split_risk_decomposition_le P (ha _) (hm l) ((hx n).2 l))
  intro n l _
  exact split_risk_upper_le P (ha _) (hm l) ((hx n).2 l)

end NonparametricBayes
