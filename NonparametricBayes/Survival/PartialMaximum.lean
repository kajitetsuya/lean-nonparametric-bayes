/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxRatio

/-! # The maximizer of the partial likelihood
If the score at a parameter β₀ is of smaller order than n, and the information at β₀ divided by n converges to a positive quadratic form, then the partial likelihood has a unique maximizer for all large n, and the maximizers converge to β₀. The covariates are bounded, and they may be in any finite-dimensional inner product space. The partial likelihood is log-concave, so no compactness of the parameter set is needed.
-/
@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace NonparametricBayes.PartialMaximum
open PartialLikelihood CoxRatio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Fixed
variable {n : ℕ} (d : Fin n → ℝ × Bool) (Z : Fin n → E)

/-- A maximizer of Cox's partial likelihood. -/
def IsMaximum (β : E) : Prop := ∀ β', logPartial d Z β' ≤ logPartial d Z β

/-- The gradient of the logarithm of the partial likelihood. -/
def gradient (β : E) : E := ∑ i ∈ fails d, (Z i-(total d Z β (d i).1)⁻¹ • ∑ j ∈ risk d (d i).1, rel Z β j • Z j)

theorem score_eq (β v : E) : score d Z β v = inner ℝ v (gradient d Z β) := by
  rw [score,gradient,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_right,real_inner_smul_right,inner_sum,wmean,inv_mul_eq_div]
  simp only [real_inner_smul_right]
  rfl

variable {d Z} {β : E}

theorem IsMaximum.score_eq_zero (h : IsMaximum d Z β) (v : E) : score d Z β v = 0 := by
  have h₁ := hasDerivAt_logPartial d Z β v 0
  rw [line_zero_eq] at h₁
  have h₂ : IsLocalMax (fun t : ℝ => logPartial d Z (β+t • v)) 0 := Eventually.of_forall fun t => by
    change logPartial d Z (β+t • v) ≤ logPartial d Z (β+(0 : ℝ) • v)
    rw [line_zero_eq]
    exact h _
  exact h₂.hasDerivAt_eq_zero h₁

theorem maximum_of_score (h : ∀ v, score d Z β v = 0) : IsMaximum d Z β := fun β' => by
  have h₁ := logPartial_le d Z (β := β) (v := β'-β) (l := 0) fun t _ => info_nonneg d Z _ _
  rw [h,add_sub_cancel] at h₁
  linarith

theorem maximum_iff : IsMaximum d Z β ↔ ∀ v, score d Z β v = 0 := ⟨fun h => h.score_eq_zero,maximum_of_score⟩

/-- The maximizer is unique if the information at some parameter is positive. -/
theorem IsMaximum.unique {K : ℝ} (hK : 0 ≤ K) (hZ : ∀ i, ‖Z i‖ ≤ K) {β₀ β' : E} (hI : ∀ v, v ≠ 0 → 0 < info d Z β₀ v) (h : IsMaximum d Z β) (h' : IsMaximum d Z β') : β' = β := by
  by_contra hne
  have hv : β'-β ≠ 0 := sub_ne_zero.mpr hne
  have h₁ := hI _ hv
  have h₂ := logPartial_le d Z (β := β) (v := β'-β) (l := Real.exp (-(2*(K*(‖β₀-β‖+‖β'-β‖))))*info d Z β₀ (β'-β)) fun t ht => by
    have k₁ := info_le_exp d hZ (β+t • (β'-β)) β₀ (β'-β)
    have k₂ : ‖β₀-(β+t • (β'-β))‖ ≤ ‖β₀-β‖+‖β'-β‖ := by
      rw [← sub_sub]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have k₃ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k₂ hK) zero_le_two)
    have k₄ := k₁.trans (mul_le_mul_of_nonneg_right k₃ (info_nonneg d Z _ _))
    have k₅ := mul_le_mul_of_nonneg_left k₄ (Real.exp_pos (-(2*(K*(‖β₀-β‖+‖β'-β‖))))).le
    rwa [← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at k₅
  rw [h.score_eq_zero,add_sub_cancel] at h₂
  have h₃ := h' β
  have h₄ := mul_pos (Real.exp_pos (-(2*(K*(‖β₀-β‖+‖β'-β‖))))) h₁
  linarith

theorem rel_continuous (i : Fin n) : Continuous fun β : E => rel Z β i := Real.continuous_exp.comp (continuous_id.inner continuous_const)

theorem logPartial_continuous : Continuous (logPartial d Z) := by
  refine continuous_finsetSum _ fun i _ => (continuous_id.inner continuous_const).sub ?_
  exact Continuous.log (continuous_finsetSum _ fun j _ => rel_continuous j) fun β => (total_pos d Z β i).ne'

variable (d Z) in
/-- The maximum partial likelihood estimator. Its value is zero if there is no maximizer. -/
def estimator : E := by
  classical exact if h : ∃ β, IsMaximum d Z β then h.choose else 0

theorem estimator_maximum (h : ∃ β, IsMaximum d Z β) : IsMaximum d Z (estimator d Z) := by
  classical
  rw [estimator,dite_eq_left h]
  exact h.choose_spec

end Fixed

variable [FiniteDimensional ℝ E] {d : ∀ n, Fin n → ℝ × Bool} {Z : ∀ n, Fin n → E} {β₀ : E} {J : E → ℝ} {K : ℝ}

/-- For all large n there is a maximizer near β₀. -/
theorem exists_maximum (hK : 0 ≤ K) (hZ : ∀ n i, ‖Z n i‖ ≤ K) (hI : ∀ v, Tendsto (fun n : ℕ => info (d n) (Z n) β₀ v/n) atTop (𝓝 (J v))) (hp : ∀ v, v ≠ 0 → 0 < J v)
    (hs : ∀ v, Tendsto (fun n : ℕ => score (d n) (Z n) β₀ v/n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ β, ‖β-β₀‖ < ε ∧ IsMaximum (d n) (Z n) β := by
  obtain ⟨c,hc,hfloor⟩ := exists_eventually_sq_norm_le_info hK hZ hI hp
  let B := stdOrthonormalBasis ℝ E
  have h₁ : Tendsto (fun n : ℕ => ∑ i, |score (d n) (Z n) β₀ (B i)/n|) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ => (hs (B i)).abs
    simpa using this
  have hδ : 0 < c*Real.exp (-(2*(K*ε)))*ε/2 := by positivity
  filter_upwards [hfloor,h₁.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0] with n h₂ h₃ hn
  have n₁ : (0 : ℝ) < n := by exact_mod_cast hn
  /- The score is small in all directions. -/
  have h₄ (v : E) : score (d n) (Z n) β₀ v ≤ ‖v‖*(∑ i, |score (d n) (Z n) β₀ (B i)/n|)*n := by
    rw [score_eq,← B.sum_inner_mul_inner,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [score_eq,abs_div,abs_of_pos n₁,mul_assoc,div_mul_cancel₀ _ n₁.ne']
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := abs_real_inner_le_norm v (B i)
    rwa [B.orthonormal.1 i,mul_one] at this
  obtain ⟨β,hβ,hmax⟩ := (isCompact_closedBall β₀ ε).exists_isMaxOn ⟨β₀,mem_closedBall_self hε.le⟩ (logPartial_continuous (d := d n) (Z := Z n)).continuousOn
  have hβ₁ : ‖β-β₀‖ ≤ ε := by rwa [mem_closedBall,dist_eq_norm] at hβ
  have hβ₂ : ‖β-β₀‖ < ε := by
    refine hβ₁.lt_of_ne fun he => ?_
    have k₁ := logPartial_le (d n) (Z n) (β := β₀) (v := β-β₀) (l := Real.exp (-(2*(K*ε)))*(c*n*ε^2)) fun t ht => by
      have g₁ := info_le_exp (d n) (hZ n) (β₀+t • (β-β₀)) β₀ (β-β₀)
      have g₂ : ‖β₀-(β₀+t • (β-β₀))‖ ≤ ε := by
        rw [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg ht.1,he]
        exact mul_le_of_le_one_left hε.le ht.2
      have g₃ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g₂ hK) zero_le_two)
      have g₄ := (h₂ (β-β₀)).trans (g₁.trans (mul_le_mul_of_nonneg_right g₃ (info_nonneg _ _ _ _)))
      rw [he] at g₄
      have g₅ := mul_le_mul_of_nonneg_left g₄ (Real.exp_pos (-(2*(K*ε)))).le
      rwa [← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at g₅
    have k₂ := h₄ (β-β₀)
    rw [he] at k₂
    have k₃ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₃ hε) n₁
    have k₄ : logPartial (d n) (Z n) β₀ ≤ logPartial (d n) (Z n) β := hmax (mem_closedBall_self hε.le)
    rw [add_sub_cancel] at k₁
    linarith
  refine ⟨β,hβ₂,maximum_of_score fun v => ?_⟩
  have k₁ := hasDerivAt_logPartial (d n) (Z n) β v 0
  rw [line_zero_eq] at k₁
  have k₂ : IsLocalMax (fun t : ℝ => logPartial (d n) (Z n) (β+t • v)) 0 := by
    have k₃ : ContinuousAt (fun t : ℝ => β+t • v) 0 := by fun_prop
    have k₄ : ∀ᶠ t : ℝ in 𝓝 0, β+t • v ∈ ball β₀ ε :=
        k₃.eventually_mem
          (by rw [line_zero_eq]; exact isOpen_ball.mem_nhds (by rwa [mem_ball,dist_eq_norm]))
    filter_upwards [k₄] with t ht
    change logPartial (d n) (Z n) (β+t • v) ≤ logPartial (d n) (Z n) (β+(0 : ℝ) • v)
    rw [line_zero_eq]
    exact hmax (ball_subset_closedBall ht)
  exact k₂.hasDerivAt_eq_zero k₁

/-- The maximum partial likelihood estimator is consistent, and for all large n it is the only maximizer. -/
theorem estimator_limit (hK : 0 ≤ K) (hZ : ∀ n i, ‖Z n i‖ ≤ K) (hI : ∀ v, Tendsto (fun n : ℕ => info (d n) (Z n) β₀ v/n) atTop (𝓝 (J v))) (hp : ∀ v, v ≠ 0 → 0 < J v)
    (hs : ∀ v, Tendsto (fun n : ℕ => score (d n) (Z n) β₀ v/n) atTop (𝓝 0)) :
    Tendsto (fun n => estimator (d n) (Z n)) atTop (𝓝 β₀) ∧ ∀ᶠ n : ℕ in atTop, ∀ β, IsMaximum (d n) (Z n) β ↔ β = estimator (d n) (Z n) := by
  obtain ⟨c,hc,hfloor⟩ := exists_eventually_sq_norm_le_info hK hZ hI hp
  have h₁ : ∀ᶠ n : ℕ in atTop, ∀ v, v ≠ 0 → 0 < info (d n) (Z n) β₀ v := by
    filter_upwards [hfloor,eventually_gt_atTop 0] with n hn hn₀ v hv
    have n₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
    have := norm_pos_iff.mpr hv
    exact lt_of_lt_of_le (by positivity) (hn v)
  constructor
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h₁,exists_maximum hK hZ hI hp hs hε] with n hn ⟨β,hβ,hβ'⟩
    rw [dist_eq_norm,hβ'.unique hK (hZ n) hn (estimator_maximum ⟨β,hβ'⟩)]
    exact hβ
  · filter_upwards [h₁,exists_maximum hK hZ hI hp hs one_pos] with n hn ⟨β,_,hβ'⟩ β'
    have h₂ := estimator_maximum ⟨β,hβ'⟩
    exact ⟨fun h => h₂.unique hK (hZ n) hn h,fun h => h ▸ h₂⟩

end NonparametricBayes.PartialMaximum
end
