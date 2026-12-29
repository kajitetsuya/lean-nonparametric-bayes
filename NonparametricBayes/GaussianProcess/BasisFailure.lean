/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.BasisPosterior

/-! # A fixed-prior counterexample to the reversed sample-size condition
Rosa, arXiv:2512.20503v1, Theorem 3, PDF p. 13. The truth is zero and the observations
are noiseless. The empirical premise holds exactly at each sample
size. The population tail is one for every shrinking radius.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.UnseenBasis

open EmpiricalGram
open scoped Topology
attribute [local instance] isProbabilityMeasure_design isProbabilityMeasure_sample
    isProbabilityMeasure_prior isMarkovKernel_response

/-- The linear span of the first `J` basis elements. -/
def spanPrefix (J : ℕ) :=
  {h : ℝ → ℝ | ∃ v : Fin J → ℝ, ∀ x, h x = ∑ j, v j * basis j.val x}

theorem zero_mem_spanPrefix (J : ℕ) : (0 : ℝ → ℝ) ∈ spanPrefix J :=
  ⟨0,by simp⟩

theorem basis_mem_spanPrefix {j J : ℕ} (hj : j < J) : basis j ∈ spanPrefix J := by
  let i := (⟨j,hj⟩ : Fin J)
  refine ⟨fun l => if l = i then 1 else 0,fun x => ?_⟩
  simp [i]

theorem tendsto_approximation {Q : ∀ n, Kernel (Data n) ℕ} [∀ n, IsMarkovKernel (Q n)]
    (hQ : ∀ n, IsPosterior prior (response n) (Q n)) :
    Tendsto (fun n => ∫⁻ x, Q n (zeroSample x) {j | basis j ∉ spanPrefix (100*level n)}
        ∂sample design n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_tail_zero hQ)
    (fun _ => bot_le) ?_
  intro n
  refine lintegral_mono fun x => measure_mono fun j hj => ?_
  exact le_of_not_gt fun h => hj (basis_mem_spanPrefix h)

theorem lintegral_sample_eq_one {n : ℕ} (R : Kernel (Data n) ℕ) [IsMarkovKernel R]
    {r : ℝ} (hr : r < 1) :
    (∫⁻ x, R (zeroSample x) {j | r < ∫ y, basis j y ^ 2 ∂design} ∂sample design n) = 1 := by
  have he : {j | r < ∫ y, basis j y ^ 2 ∂design} = univ := by
    ext j
    simp [sq,integral_design_eq_ite,hr]
  rw [he]
  simp

theorem counterexample {Q : ∀ n, Kernel (Data n) ℕ} [∀ n, IsMarkovKernel (Q n)]
    (hQ : ∀ n, IsPosterior prior (response n) (Q n)) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) :
    (∀ n, (∫⁻ x, Q n (zeroSample x) {j | n*(e n)^2 < empiricalLoss x (basis j)}
      ∂sample design n) = 0) ∧
    Tendsto (fun n => ∫⁻ x, Q n (zeroSample x) {j | basis j ∉ spanPrefix (100*level n)}
      ∂sample design n) atTop (𝓝 0) ∧
    ∀ M : ℝ, ∀ᶠ n in atTop,
      (∫⁻ x, Q n (zeroSample x) {j | (M*e n)^2 < ∫ y, basis j y ^ 2 ∂design}
        ∂sample design n) = 1 := by
  refine ⟨fun n => lintegral_sample_eq_zero (hQ n) (e n),tendsto_approximation hQ,fun M => ?_⟩
  have ht := (he.const_mul M).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact lintegral_sample_eq_one _ hn

end NonparametricBayes.UnseenBasis
