/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.Atom
public import NonparametricBayes.Contraction.Rates

/-!
# A boundary rate without entropy or KL assumptions

At an outcome with likelihood θⁿ on the unit interval (for example, n successes
in a Bernoulli model), a uniform prior contracts at 1/(n+1) when θ₀ = 1.
The proof uses only the likelihood of the observed atom. GV (2017), Definition
8.1, pp. 192–193, and Bayes's formula (1.1), p. 7.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.Examples

/-- Finite-sample upper bound for every positive multiplier. -/
theorem power_tail {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {K : Kernel ℝ X} [IsMarkovKernel K] {R : Kernel X ℝ} [IsMarkovKernel R]
    (hR : IsPosterior (volume.restrict (Icc (0:ℝ) 1)) K R)
    {x : X} {n : ℕ} (hk : ∀ θ ∈ Icc (0:ℝ) 1, K θ {x} = ENNReal.ofReal (θ ^ n))
    {M : ℝ} (hM : 0 < M) :
    R x {θ | ENNReal.ofReal M * ENNReal.ofReal (1 / ((n:ℝ)+1)) ≤
      ENNReal.ofReal |1-θ|} ≤ ENNReal.ofReal (Real.exp (-M)) := by
  let r := M / ((n:ℝ)+1)
  let a := max 0 (1-r)
  have hr : 0 < r := by unfold r; positivity
  have ha : a ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ hr.le)⟩
  have hs : ∀ᵐ θ ∂R x, θ ∈ Icc (0:ℝ) 1 := by
    apply (mem_ae_iff_prob_eq_one measurableSet_Icc).mpr
    rw [hR.power_cdf_eq hk (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
    simp
  apply le_trans (b := R x (Icc 0 a))
  · apply measure_mono_ae
    filter_upwards [hs] with θ hθ
    intro h
    change ENNReal.ofReal M * ENNReal.ofReal _ ≤ ENNReal.ofReal |1-θ| at h
    rw [← ENNReal.ofReal_mul hM.le, abs_of_nonneg (sub_nonneg.mpr hθ.2),
      ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hθ.2), mul_one_div] at h
    exact ⟨hθ.1, (le_sub_comm.mp h).trans (le_max_right _ _)⟩
  rw [hR.power_cdf_eq hk ha]
  apply ENNReal.ofReal_le_ofReal
  have hle : a ≤ Real.exp (-r) :=
    max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (-r)])
  apply (pow_le_pow_left₀ ha.1 hle (n+1)).trans
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  unfold r
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

/-- Every posterior version has the boundary rate, with no constraints on the
distribution of observations other than the displayed atomic likelihood. -/
theorem power_contracts {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    [∀ n, MeasurableSingletonClass (X n)]
    {K : ∀ n, Kernel ℝ (X n)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (X n) ℝ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (volume.restrict (Icc (0:ℝ) 1)) (K n) (R n))
    (x : ∀ n, X n) (hk : ∀ n, ∀ θ ∈ Icc (0:ℝ) 1,
      K n θ {x n} = ENNReal.ofReal (θ ^ n)) :
    Contracts atTop (fun n => Measure.dirac (x n)) R
      (fun _ θ => ENNReal.ofReal |1-θ|) (fun n => ENNReal.ofReal (1 / ((n:ℝ)+1))) := by
  intro M hM
  refine rejects_of_mean (fun n => measurableSet_le measurable_const (by fun_prop)) ?_
  have he : Tendsto (fun n => ENNReal.ofReal (Real.exp (-M n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hM.eventually (eventually_gt_atTop 0)] with n hn
  rw [lintegral_dirac]
  exact power_tail (hR n) (hk n) hn

/-- At the same scale the tail is at least 1-M for 0 ≤ M ≤ 1.
In particular M = 1/2 leaves at least half of the posterior outside the ball. -/
theorem power_tail_lower {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {K : Kernel ℝ X} [IsMarkovKernel K] {R : Kernel X ℝ} [IsMarkovKernel R]
    (hR : IsPosterior (volume.restrict (Icc (0:ℝ) 1)) K R)
    {x : X} {n : ℕ} (hk : ∀ θ ∈ Icc (0:ℝ) 1, K θ {x} = ENNReal.ofReal (θ ^ n))
    {M : ℝ} (hM : M ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal (1-M) ≤ R x {θ | ENNReal.ofReal M * ENNReal.ofReal (1 / ((n:ℝ)+1)) ≤
      ENNReal.ofReal |1-θ|} := by
  let r := M / ((n:ℝ)+1)
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hr : r ≤ 1 := (div_le_iff₀ hn).mpr (by nlinarith [hM.2, Nat.cast_nonneg (α := ℝ) n])
  have ha : 1-r ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hr, sub_le_self _ (div_nonneg hM.1 hn.le)⟩
  apply le_trans (b := R x (Icc 0 (1-r)))
  · rw [hR.power_cdf_eq hk ha]
    apply ENNReal.ofReal_le_ofReal
    have he := one_add_mul_le_pow (by linarith : -2 ≤ -r) (n+1)
    have hr' : ((n:ℝ)+1) * r = M := by unfold r; field_simp
    push_cast at he
    rw [sub_eq_add_neg 1 r]
    linarith
  apply measure_mono
  intro θ hθ
  change ENNReal.ofReal M * ENNReal.ofReal _ ≤ ENNReal.ofReal |1-θ|
  rw [← ENNReal.ofReal_mul hM.1, mul_one_div]
  exact ENNReal.ofReal_le_ofReal ((le_sub_comm.mp hθ.2).trans (le_abs_self _))

end NonparametricBayes.Examples
