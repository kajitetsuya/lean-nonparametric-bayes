/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.MeanTreeRisk

/-! # Posterior uniform contraction from a balancing cutoff
Castillo (2017), Theorem 1, p. 2078 and (15), p. 2083.
The tail constant is chosen for an arbitrary target probability
before taking the sample size large. No exact dyadic identity
for the cutoff is required.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal ENNReal Topology
namespace NonparametricBayes

theorem exists_depth_tail {c : ℝ} (hc : 0 < c) {u : ℝ≥0∞} (hu : 0 < u) :
    ∃ H : ℝ, 0 < H ∧ 2*exp (-(c*H^2/256)) ≤ 1/2 ∧
      ENNReal.ofReal (16*exp (-(c*H^2/256))) < u := by
  have hd : Tendsto (fun H : ℝ => c*H^2/256) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hc).atTop_div_const (by norm_num)
  have he : Tendsto (fun H : ℝ => exp (-(c*H^2/256))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp hd
  have h₁ := he.const_mul 2
  have h₂ := ENNReal.tendsto_ofReal (he.const_mul 16)
  rw [mul_zero] at h₁
  rw [mul_zero,ENNReal.ofReal_zero] at h₂
  obtain ⟨H,hH,hl,hr⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      (h₂.eventually (gt_mem_nhds hu)))).exists
  exact ⟨H,hH,hl.le,hr⟩

def SupPosteriorRate (P : Measure (ℕ → Bool))
    (R : ∀ n : ℕ, Kernel (TreeData n) (ProbabilityMeasure (ℕ → Bool))) (r : ℕ → ℝ) : Prop :=
  ∀ M : ℕ → ℝ, Tendsto M atTop atTop →
    Tendsto (fun n => ∫⁻ y, R n y (pathSupBall P (M n*r n)) ∂sampleLaw P n) atTop (𝓝 1)

theorem RegularTree.supPosteriorRate_rate_of_cut {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    {a : ℕ → ℝ≥0} {b c C : ℝ} (h : RegularTree P a b c C)
    (hb : 0 < b) (hu : b < 1) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : ∀ j, 0 < a j) (hs : Summable (fun j => (a j:ℝ)⁻¹)) (hp : P ≪ uniformPaths Bool)
    {R : ∀ n : ℕ, Kernel (TreeData n) (ProbabilityMeasure (ℕ → Bool))}
    [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (binaryLawPrior a) (sampleIID (ℕ → Bool) n) (R n))
    {A : ℝ} (hA : 0 < A) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hcut : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m+1:ℝ)*2^m ≤ n*(b^m)^2 ∧ b^m ≤ A*r n) :
    SupPosteriorRate P R r := by
  intro M hM
  let S := fun n => pathSupBall P (M n*r n)
  have hS (n) : MeasurableSet (S n) := measurableSet_pathSupBall _ _
  have hh : Tendsto (fun n => ∫⁻ y, R n y (S n)ᶜ ∂sampleLaw P n) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun z hz => (not_lt_of_ge bot_le hz).elim,?_⟩
    intro u hu'
    obtain ⟨H,hH,hd,he⟩ := exists_depth_tail hc hu'
    let K := depthConstant b C (2*H+C^2/c)
    have hk : 0 ≤ K := by
      have := sub_pos.mpr hu
      unfold K depthConstant
      positivity
    have hl := hr.const_mul (H*A)
    rw [mul_zero] at hl
    filter_upwards [hcut,hl.eventually (gt_mem_nhds zero_lt_one),
      hM.eventually (eventually_ge_atTop (K*A))] with n hn hl' hM'
    obtain ⟨m,hm,hb'⟩ := hn
    have hr' : 0 ≤ r n := nonneg_of_mul_nonneg_right (le_trans (by positivity) hb') hA
    have ht : H*b^m ≤ 1 := by
      rw [mul_assoc] at hl'
      exact (mul_le_mul_of_nonneg_left hb' hH.le).trans hl'.le
    have hδ : K*b^m ≤ M n*r n := by
      refine (mul_le_mul_of_nonneg_left hb' hk).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hM' hr'
    exact (h.mean_tail_le hb hu hc hC ha hs hp hm hH ht hd (hR n) hδ).trans_lt he
  have h₁ := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) hh (by simp)
  rw [tsub_zero] at h₁
  refine h₁.congr fun n => ?_
  change 1-(∫⁻ y, R n y (S n)ᶜ ∂sampleLaw P n) = ∫⁻ y, R n y (S n) ∂sampleLaw P n
  rw [← Measure.bind_apply (hS n).compl (R n).aemeasurable,
    ← Measure.bind_apply (hS n) (R n).aemeasurable]
  change 1-(R n ∘ₘ sampleLaw P n) (S n)ᶜ = (R n ∘ₘ sampleLaw P n) (S n)
  rw [← measure_univ (μ := R n ∘ₘ sampleLaw P n),← measure_compl (hS n).compl (measure_ne_top _ _),
    compl_compl]

end NonparametricBayes
