/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxDensity
public import NonparametricBayes.Survival.LocalPosterior
public import Mathlib.Analysis.Convex.Deriv

/-! # Likelihood ratios of the regression coefficient in the proportional hazard model
GV (2017), Theorem 13.36, p. 427, for a fixed data sequence. The posterior density of the regression coefficient has the shape of a normal density with the efficient information, at the scale 1/√n around the maximizer of the partial likelihood. The covariates may be in any finite-dimensional inner product space.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxRatio
open HazardMoments hiding moment
open CoxFactors CoxNorming CoxTails CoxBounds CoxLipschitz PartialLikelihood CoxDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Curvature
variable {n : ℕ} {d : Fin n → ℝ × Bool} {Z : Fin n → E} {K : ℝ}

/-- Along a ray, the logarithm of the partial likelihood is concave. -/
theorem ray_le (β v : E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t*(logPartial d Z (β+v)-logPartial d Z β) ≤ logPartial d Z (β+t • v)-logPartial d Z β := by
  have h₁ (t : ℝ) := hasDerivAt_logPartial d Z β v t
  have h₂ (t : ℝ) := hasDerivAt_score d Z β v t
  have e : deriv (fun t : ℝ => logPartial d Z (β+t • v)) = fun t => score d Z (β+t • v) v := funext fun t => (h₁ t).deriv
  have h₃ : Antitone fun t : ℝ => score d Z (β+t • v) v := antitone_of_deriv_nonpos (fun t => (h₂ t).differentiableAt) fun t => by
    rw [(h₂ t).deriv]
    exact neg_nonpos.mpr (info_nonneg d Z _ v)
  have h₄ : ConcaveOn ℝ univ fun t : ℝ => logPartial d Z (β+t • v) := Antitone.concaveOn_univ_of_deriv (fun t => (h₁ t).differentiableAt) (by rw [e]; exact h₃)
  have h₅ := h₄.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (sub_nonneg.mpr ht') ht (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,line_zero_eq,line_one_eq] at h₅
  linarith

theorem wvar_le {ι : Type*} {s : Finset ι} {a b : ι → ℝ} {M : ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (h : 0 < ∑ i ∈ s, a i) (hb : ∀ i ∈ s, b i^2 ≤ M) : wvar s a b ≤ M := by
  rw [wvar_eq h]
  have h₁ : (∑ i ∈ s, a i*b i^2)/∑ i ∈ s, a i ≤ M := by
    rw [div_le_iff₀ h,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hb i hi) (ha i hi)
  linarith [sq_nonneg (wmean s a b)]

theorem wvar_add_le {ι : Type*} {s : Finset ι} {a b c : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i)
    (h : 0 < ∑ i ∈ s, a i) : wvar s a (fun i => b i+c i) ≤ 2*wvar s a b+2*wvar s a c := by
  have h₁ := sum_center (b := fun i => b i+c i) h (wmean s a b+wmean s a c)
  have h₂ : ∑ i ∈ s, a i*(b i+c i-(wmean s a b+wmean s a c))^2 ≤ 2*∑ i ∈ s, a i*(b i-wmean s a b)^2+2*∑ i ∈ s, a i*(c i-wmean s a c)^2 := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_nonneg (ha i hi) (sq_nonneg (b i-wmean s a b-(c i-wmean s a c)))
    linarith
  have h₃ : 0 ≤ (∑ i ∈ s, a i)*(wmean s a (fun i => b i+c i)-(wmean s a b+wmean s a c))^2 := by positivity
  rw [wvar,wvar,wvar,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) h.le

theorem info_add_le (β u v : E) : info d Z β (u+v) ≤ 2*info d Z β u+2*info d Z β v := by
  rw [info,info,info,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [inner_add_left]
  exact wvar_add_le (fun j _ => (rel_pos Z β j).le) (total_pos d Z β i)

theorem info_le (hZ : ∀ i, ‖Z i‖ ≤ K) (β v : E) : info d Z β v ≤ n*(K*‖v‖)^2 := by
  have h₁ : ∀ i ∈ fails d, wvar (risk d (d i).1) (rel Z β) (fun j => inner ℝ v (Z j)) ≤ (K*‖v‖)^2 := fun i _ =>
    wvar_le (fun j _ => (rel_pos Z β j).le) (total_pos d Z β i) fun j _ => by
      have h := (abs_real_inner_le_norm v (Z j)).trans ((mul_le_mul_of_nonneg_left (hZ j) (norm_nonneg v)).trans_eq (mul_comm _ _))
      rw [← sq_abs (inner ℝ v (Z j))]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine (Finset.sum_le_card_nsmul _ _ _ h₁).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) (sq_nonneg _)

end Curvature

/-- The conditions on the data. -/
structure Regular (d : ∀ n, Fin n → ℝ × Bool) (Z : ∀ n, Fin n → E) (β₀ : E) (m : ℕ → E) (J : E → ℝ) (a b r K : ℝ) : Prop where
  rate_pos : 0 < r
  times : ∀ n i, (d n i).1 ∈ Icc a b
  distinct : ∀ n i j, (d n i).2 = true → (d n j).2 = true → (d n i).1 = (d n j).1 → i = j
  bounded : ∀ n i, ‖Z n i‖ ≤ K
  bound_nonneg : 0 ≤ K
  risk : ∀ᶠ n : ℕ in atTop, r*n ≤ (risk (d n) b).card
  center : Tendsto m atTop (𝓝 β₀)
  score : ∀ᶠ n : ℕ in atTop, ∀ v, score (d n) (Z n) (m n) v = 0
  information : ∀ v, Tendsto (fun n : ℕ => info (d n) (Z n) β₀ v/n) atTop (𝓝 (J v))
  information_pos : ∀ v, v ≠ 0 → 0 < J v

variable {d : ∀ n, Fin n → ℝ × Bool} {Z : ∀ n, Fin n → E} {β₀ : E} {m : ℕ → E} {J : E → ℝ} {a b r K : ℝ}

/-- The information is at least of the order n, uniformly over the directions. -/
theorem exists_eventually_sq_norm_le_info [FiniteDimensional ℝ E] (hK : 0 ≤ K)
    (hZ : ∀ n i, ‖Z n i‖ ≤ K)
      (hI : ∀ v, Tendsto (fun n : ℕ => info (d n) (Z n) β₀ v/n) atTop (𝓝 (J v)))
        (hp : ∀ v, v ≠ 0 → 0 < J v) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ v, c*n*‖v‖^2 ≤
          info (d n) (Z n) β₀ v := by
  have hloc (u : E) (hu : u ∈ sphere (0 : E) 1) : ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ ball u ρ, c*n ≤ info (d n) (Z n) β₀ v := by
    have hu₀ : u ≠ 0 := fun h₀ => by
      rw [h₀,mem_sphere,dist_self] at hu
      exact zero_ne_one hu
    have hJ := hp u hu₀
    have hs : 0 < √(J u) := Real.sqrt_pos.mpr hJ
    refine ⟨J u/8,√(J u)/(4*(K+1)),by positivity,by positivity,?_⟩
    filter_upwards [(hI u).eventually (lt_mem_nhds (half_lt_self hJ)),eventually_gt_atTop 0] with n hn hn₀ v hv
    have n₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
    rw [lt_div_iff₀ n₁] at hn
    have h₁ := info_add_le (d := d n) (Z := Z n) β₀ v (u-v)
    rw [add_sub_cancel] at h₁
    have h₂ := info_le (d := d n) (hZ n) β₀ (u-v)
    have h₃ : K*‖u-v‖ ≤ √(J u)/4 := by
      rw [mem_ball,dist_comm,dist_eq_norm,lt_div_iff₀ (by positivity)] at hv
      nlinarith [norm_nonneg (u-v)]
    have h₄ : (K*‖u-v‖)^2 ≤ J u/16 := by
      refine (pow_le_pow_left₀ (by positivity) h₃ 2).trans (le_of_eq ?_)
      rw [div_pow,Real.sq_sqrt hJ.le]
      norm_num
    have h₅ := mul_le_mul_of_nonneg_left h₄ n₁.le
    have h₆ := mul_pos hJ n₁
    linarith
  choose! c ρ hc hρ hn using hloc
  obtain ⟨t,ht,hcov⟩ := (isCompact_sphere (0 : E) 1).elim_nhds_subcover (fun u => ball u (ρ u)) fun u hu => ball_mem_nhds u (hρ u hu)
  obtain ⟨c₀,hc₀,hle⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ u ∈ t, c₀ ≤ c u := by
    rcases t.eq_empty_or_nonempty with h₀ | h₀
    · exact ⟨1,one_pos,fun u hu => by rw [h₀] at hu; exact absurd hu (Finset.notMem_empty u)⟩
    · obtain ⟨u,hu,hmin⟩ := t.exists_min_image c h₀
      exact ⟨c u,hc u (ht u hu),hmin⟩
  refine ⟨c₀,hc₀,?_⟩
  filter_upwards [(Filter.eventually_all_finset t).mpr fun u hu => hn u (ht u hu)] with n hn v
  rcases eq_or_ne v 0 with rfl | hv
  · rw [norm_zero]
    have := info_nonneg (d n) (Z n) β₀ 0
    simpa using this
  have hv₀ : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hv₀.ne']
  obtain ⟨u,hu,hu'⟩ := mem_iUnion₂.mp (hcov hw)
  have h₁ := (mul_le_mul_of_nonneg_right (hle u hu) (Nat.cast_nonneg n)).trans (hn u hu _ hu')
  rw [info_smul,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h₁
  exact h₁

theorem Regular.exists_eventually_sq_norm_le_info [FiniteDimensional ℝ E]
    (h : Regular d Z β₀ m J a b r K) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ v, c*n*‖v‖^2 ≤
      info (d n) (Z n) β₀ v :=
  CoxRatio.exists_eventually_sq_norm_le_info h.bound_nonneg h.bounded h.information
      h.information_pos

/-- The bounds of the logarithm of the partial likelihood around its maximizer. -/
theorem Regular.exists_expansion [FiniteDimensional ℝ E] (h : Regular d Z β₀ m J a b r K) : ∃ c : ℝ,
    0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (∀ M v, ‖v‖ ≤ M → logPartial (d n) (Z n) (m n+v)-logPartial (d n) (Z n) (m n) ≤ -(c*Real.exp (-(2*(K*M)))*n*‖v‖^2)) ∧
    ∀ v, 1 ≤ ‖v‖ → logPartial (d n) (Z n) (m n+v)-logPartial (d n) (Z n) (m n) ≤ -(c*Real.exp (-(2*K))*n*‖v‖) := by
  obtain ⟨c,hc,hfloor⟩ := h.exists_eventually_sq_norm_le_info
  have hK := h.bound_nonneg
  refine ⟨c*Real.exp (-(2*K))/2,by positivity,?_⟩
  have hcenter : ∀ᶠ n in atTop, ‖β₀-m n‖ < 1 := by
    have := (tendsto_const_nhds (x := β₀)).sub h.center
    rw [sub_self] at this
    have := this.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  filter_upwards [hfloor,h.score,hcenter] with n h₁ h₂ h₃
  have first (M : ℝ) (v : E) (hv : ‖v‖ ≤ M) : logPartial (d n) (Z n) (m n+v)-logPartial (d n) (Z n) (m n) ≤ -(c*Real.exp (-(2*K))/2*Real.exp (-(2*(K*M)))*n*‖v‖^2) := by
    have h₄ := logPartial_le (d n) (Z n) (β := m n) (v := v) (l := c*Real.exp (-(2*K))*Real.exp (-(2*(K*M)))*n*‖v‖^2) fun t ht => by
      have k₁ := info_le_exp (d n) (h.bounded n) (m n+t • v) β₀ v
      have k₂ : ‖β₀-(m n+t • v)‖ ≤ 1+M := by
        have e : β₀-(m n+t • v) = β₀-m n-t • v := by abel
        rw [e]
        refine (norm_sub_le _ _).trans (add_le_add h₃.le ?_)
        rw [norm_smul,Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv
      have k₃ : Real.exp (2*(K*‖β₀-(m n+t • v)‖)) ≤ Real.exp (2*K+2*(K*M)) := Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left k₂ hK])
      have k₄ := ((h₁ v).trans k₁).trans (mul_le_mul_of_nonneg_right k₃ (info_nonneg _ _ _ _))
      have k₅ := mul_le_mul_of_nonneg_left k₄ (Real.exp_pos (-(2*K+2*(K*M)))).le
      rw [← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,neg_add,Real.exp_add] at k₅
      linarith
    rw [h₂ v] at h₄
    linarith
  refine ⟨first,fun v hv => ?_⟩
  have hv₀ : 0 < ‖v‖ := by linarith
  have h₄ :=
      ray_le (d := d n) (Z := Z n) (m n) v (t := ‖v‖⁻¹) (by positivity) (inv_le_one_of_one_le₀ hv)
  have h₅ : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hv₀.ne']
  have h₆ := h₄.trans (first 1 _ h₅.le)
  rw [h₅,inv_mul_eq_div,div_le_iff₀ hv₀,mul_one] at h₆
  linarith

/-- The limit of the logarithm of the ratio of the partial likelihoods at the scale 1/√n. -/
theorem Regular.tendsto_logPartial_sub_logPartial (h : Regular d Z β₀ m J a b r K) (v : E) :
    Tendsto (fun n : ℕ => logPartial (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v)-logPartial (d n) (Z n) (m n)) atTop (𝓝 (-(J v/2))) := by
  have hK := h.bound_nonneg
  have hs : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨e,he⟩ : ∃ e : ℕ → ℝ, e = fun n => 2*(K*(‖m n-β₀‖+(√(n : ℝ))⁻¹*‖v‖)) := ⟨_,rfl⟩
  have he₀ : Tendsto e atTop (𝓝 0) := by
    have h₁ := (h.center.sub_const β₀).norm
    rw [sub_self,norm_zero] at h₁
    have h₂ := ((h₁.add (hs.mul_const ‖v‖)).const_mul K).const_mul 2
    simp only [zero_mul,add_zero,mul_zero] at h₂
    rwa [he]
  have hu : Tendsto (fun n => -(Real.exp (-e n)*(info (d n) (Z n) β₀ v/n)/2)) atTop (𝓝 (-(J v/2))) := by
    have h₁ := (((Real.continuous_exp.tendsto _).comp he₀.neg).mul (h.information v)).div_const 2
    rw [neg_zero,Real.exp_zero,one_mul] at h₁
    exact h₁.neg
  have hl : Tendsto (fun n => -(Real.exp (e n)*(info (d n) (Z n) β₀ v/n)/2)) atTop (𝓝 (-(J v/2))) := by
    have h₁ := (((Real.continuous_exp.tendsto _).comp he₀).mul (h.information v)).div_const 2
    rw [Real.exp_zero,one_mul] at h₁
    exact h₁.neg
  have key : ∀ᶠ n : ℕ in atTop, -(Real.exp (e n)*(info (d n) (Z n) β₀ v/n)/2) ≤ logPartial (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v)-logPartial (d n) (Z n) (m n) ∧
      logPartial (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v)-logPartial (d n) (Z n) (m n) ≤ -(Real.exp (-e n)*(info (d n) (Z n) β₀ v/n)/2) := by
    filter_upwards [h.score] with n h₁
    have hr : 0 ≤ (√(n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have e₁ : info (d n) (Z n) β₀ ((√(n : ℝ))⁻¹ • v) = info (d n) (Z n) β₀ v/n := by
      rw [info_smul,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n),inv_mul_eq_div]
    have b₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 2*(K*‖m n+t • ((√(n : ℝ))⁻¹ • v)-β₀‖) ≤ e n := by
      have e₂ : m n+t • ((√(n : ℝ))⁻¹ • v)-β₀ = m n-β₀+t • ((√(n : ℝ))⁻¹ • v) := by abel
      have b₂ : ‖m n+t • ((√(n : ℝ))⁻¹ • v)-β₀‖ ≤ ‖m n-β₀‖+(√(n : ℝ))⁻¹*‖v‖ := by
        rw [e₂]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg hr]
        exact mul_le_of_le_one_left (by positivity) ht.2
      rw [he]
      linarith [mul_le_mul_of_nonneg_left b₂ hK]
    have h₂ := logPartial_le (d n) (Z n) (β := m n) (v := (√(n : ℝ))⁻¹ • v) (l := Real.exp (-e n)*(info (d n) (Z n) β₀ v/n)) fun t ht => by
      have k₁ := info_le_exp (d n) (h.bounded n) (m n+t • ((√(n : ℝ))⁻¹ • v)) β₀ ((√(n : ℝ))⁻¹ • v)
      rw [norm_sub_rev] at k₁
      have k₂ := k₁.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (b₁ t ht)) (info_nonneg _ _ _ _))
      have k₃ := mul_le_mul_of_nonneg_left k₂ (Real.exp_pos (-e n)).le
      rwa [← mul_assoc (Real.exp _) (Real.exp _),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,e₁] at k₃
    have h₃ := le_logPartial (d n) (Z n) (β := m n) (v := (√(n : ℝ))⁻¹ • v) (u := Real.exp (e n)*(info (d n) (Z n) β₀ v/n)) fun t ht => by
      have k₁ := info_le_exp (d n) (h.bounded n) β₀ (m n+t • ((√(n : ℝ))⁻¹ • v)) ((√(n : ℝ))⁻¹ • v)
      rw [e₁] at k₁
      have k₂ : 0 ≤ info (d n) (Z n) β₀ v/n := div_nonneg (info_nonneg _ _ _ _) (Nat.cast_nonneg _)
      exact k₁.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (b₁ t ht)) k₂)
    rw [h₁] at h₂ h₃
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)

variable [MeasurableSpace E] [BorelSpace E] {α : Measure ℝ} {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {l A B C γ κ : ℝ}

/-- The ratio of the posterior density to its value at the maximizer of the partial likelihood. -/
def likelihoodRatio (α : Measure ℝ) (q : ℝ → ℝ → ℝ) (b : ℝ) (d : ∀ n, Fin n → ℝ × Bool) (Z : ∀ n, Fin n → E) (m : ℕ → E) (n : ℕ) (β : E) : ℝ := density α q b (d n) (Z n) β/density α q b (d n) (Z n) (m n)

theorem tendsto_root_power {γ : ℝ} (hγ : 1/2 < γ) :
    Tendsto (fun n : ℕ => (n : ℝ)^(1-γ)*(√(n : ℝ))⁻¹) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => (n : ℝ)^(-(γ-1/2))) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn
  change (n : ℝ)^(-(γ-1/2)) = (n : ℝ)^(1-γ)*(√(n : ℝ))⁻¹
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hn₁.le,← Real.rpow_add hn₁]
  congr 1
  ring

/-- On balls, the likelihood ratio is the ratio of the partial likelihoods up to a factor close to one. -/
theorem Regular.exists_compare (h : Regular d Z β₀ m J a b r K)
    (hI : Intensity α q q₀ a b l A B C γ κ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, 0 < density α q b (d n) (Z n) (m n) ∧ ∀ v, ‖v‖ ≤ M → 0 < likelihoodRatio α q b d Z m n (m n+v) ∧
      |Real.log (likelihoodRatio α q b d Z m n (m n+v))-(logPartial (d n) (Z n) (m n+v)-logPartial (d n) (Z n) (m n))| ≤ D*((n : ℝ)^(1-γ)*‖v‖) := by
  obtain ⟨D,N,hD,h₁⟩ :=
      hI.exists_compact (E := E) h.bound_nonneg h.rate_pos (M := ‖β₀‖+1+M) (by positivity)
  have hcenter : ∀ᶠ n in atTop, ‖m n‖ < ‖β₀‖+1 := h.center.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨D,hD,?_⟩
  filter_upwards [h.risk,hcenter,tendsto_natCast_atTop_atTop.eventually_ge_atTop N] with n hr hc hN
  obtain ⟨g₁,g₂⟩ := h₁ n (d n) (Z n) hN (h.times n) (h.bounded n) hr
  have pos (β : E) (hβ : ‖β‖ ≤ ‖β₀‖+1+M) : 0 < density α q b (d n) (Z n) β := density_pos fun i _ =>
    lt_of_lt_of_le (mul_pos (by linarith [hI.lower_pos]) (div_pos (rel_pos _ β i) (total_pos _ _ β i))) (g₁ β hβ i)
  have hm : ‖m n‖ ≤ ‖β₀‖+1+M := by linarith
  refine ⟨pos _ hm,fun v hv => ?_⟩
  have hv' : ‖m n+v‖ ≤ ‖β₀‖+1+M := (norm_add_le _ _).trans (by linarith)
  refine ⟨div_pos (pos _ hv') (pos _ hm),?_⟩
  have g₃ := g₂ (m n) (m n+v) hm hv'
  rw [add_sub_cancel_left] at g₃
  rwa [likelihoodRatio,Real.log_div (pos _ hv').ne' (pos _ hm).ne']

/-- The likelihood ratio at the scale 1/√n converges to the ratio of normal densities. -/
theorem Regular.tendsto_likelihoodRatio (h : Regular d Z β₀ m J a b r K)
    (hI : Intensity α q q₀ a b l A B C γ κ) (hγ : 1/2 < γ) (v : E) :
    Tendsto (fun n : ℕ => likelihoodRatio α q b d Z m n (m n+(√(n : ℝ))⁻¹ • v)) atTop (𝓝 (Real.exp (-(J v/2)))) := by
  obtain ⟨D,hD,h₁⟩ := h.exists_compare hI (norm_nonneg v)
  have h₂ : Tendsto (fun n : ℕ => Real.log (likelihoodRatio α q b d Z m n (m n+(√(n : ℝ))⁻¹ • v))-(logPartial (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v)-logPartial (d n) (Z n) (m n))) atTop (𝓝 0) := by
    have h₃ := ((tendsto_root_power hγ).mul_const ‖v‖).const_mul D
    rw [zero_mul,mul_zero] at h₃
    refine squeeze_zero_norm' ?_ h₃
    filter_upwards [h₁,eventually_ge_atTop 1] with n hn hn₁
    have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn₁)
    have e : ‖(√(n : ℝ))⁻¹ • v‖ = (√(n : ℝ))⁻¹*‖v‖ := by rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    have h₄ := (hn.2 ((√(n : ℝ))⁻¹ • v) (by rw [e]; exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ hs))).2
    rw [e,← mul_assoc ((n : ℝ)^(1-γ))] at h₄
    exact h₄
  have h₃ := h₂.add (h.tendsto_logPartial_sub_logPartial v)
  rw [zero_add] at h₃
  refine ((Real.continuous_exp.tendsto _).comp h₃).congr' ?_
  filter_upwards [h₁,eventually_ge_atTop 1] with n hn hn₁
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn₁)
  have e : ‖(√(n : ℝ))⁻¹ • v‖ = (√(n : ℝ))⁻¹*‖v‖ := by rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have h₄ := (hn.2 ((√(n : ℝ))⁻¹ • v) (by rw [e]; exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ hs))).1
  rw [Function.comp_apply,sub_add_cancel,Real.exp_log h₄]

end NonparametricBayes.CoxRatio
end
