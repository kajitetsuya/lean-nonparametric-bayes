/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.HazardLimit
import NonparametricBayes.Survival.JointLimit
import NonparametricBayes.Survival.CoxHazard
import NonparametricBayes.Survival.CoxDrift

/-! # The posterior of the cumulative hazard function in the Cox model for a given regression coefficient
GV (2017), Theorem 13.36, p. 427. For the coefficient m_n+h/√n, the posterior process, centered at Breslow's estimator for the coefficient m_n and scaled by √n, converges weakly to the time-changed Brownian motion minus the function ⟨h,e(t)⟩.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.CoxConditional
open HazardMoments hiding moment
open CoxFormulas hiding norming
open EmpiricalProcess.CubeRoot JumpProcess JumpAsymptotics HazardPaths SmoothPrior KnownJumps ProcessLaw CensoredData SurvivalConjugacy HazardMarks ProcessLimit PartialLikelihood CoxBounds CoxDensity CoxRatio CoxDrift CoxHazard CoxLink
open HazardLimit (noTimes noLaws Failures IsLimit)

theorem dist_le {T : Type*} {z w : LInf T} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ t, |z t-w t| ≤ ε) :
    dist z w ≤ ε := by
  rw [dist_eq_norm]
  exact lp.norm_le_of_forall_le hε h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Law
variable {n : ℕ}

/-- The laws of the jumps at the failure times, given the coefficient. -/
def jumpLaw (q : ℝ → ℝ → ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) : Failures d → Measure ℝ := jumpLaws rate noTimes noLaws (sizeKernel q) 0 d (β,Z)

instance (q : ℝ → ℝ → ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) (k : Failures d) : IsProbabilityMeasure (jumpLaw q d Z β k) := by unfold jumpLaw; infer_instance

/-- The posterior law of the points of the cumulative hazard function, given the coefficient. -/
def conditional (α : Measure ℝ) [SigmaFinite α] (q : ℝ → ℝ → ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) : Measure (Measure (ℝ × ℝ)) := processLaw (newTimes noTimes d) (jumpLaw q d Z β) (CoxLink.updated α q d Z β)

instance (α : Measure ℝ) [SigmaFinite α] (q : ℝ → ℝ → ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E)
    (β : E) : IsProbabilityMeasure (conditional α q d Z β) := isProbabilityMeasure_processLaw _ _ _

theorem ae_jumpLaw_unit_mem_Icc {q : ℝ → ℝ → ℝ} (hq : Measurable (Function.uncurry q))
    (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) (k : Failures d) : ∀ᵐ s ∂jumpLaw q d Z β k,
      s ∈ Icc (0 : ℝ) 1 := by
  cases k with
  | inl e => exact e.elim
  | inr i => exact ae_proportional_unit_mem_Icc (ae_sizeKernel_unit_mem_Icc hq _) _
               ⟨le_rfl,zero_le_one⟩

/-- Sums over the fixed times of the posterior are sums over the failures. -/
theorem sum_failures {d : Fin n → ℝ × Bool} (h : ∀ i j, (d i).2 = true → (d j).2 = true → (d i).1 = (d j).1 → i = j) (g : ℝ → ℝ) (t : ℝ) :
    ∑ k : Failures d, (if newTimes noTimes d k ≤ t then g (newTimes noTimes d k) else 0) = ∑ i ∈ fails d, if (d i).1 ≤ t then g (d i).1 else 0 := by
  rw [HazardLimit.sum_failures h g t,fails,Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => ite_and _ _ _ _

theorem card_failures_le (d : Fin n → ℝ × Bool) : Fintype.card (Failures d) ≤ n := by
  have h₁ : Function.Injective (Sum.elim (fun e : Empty => e.elim) (fun i : New noTimes d => i.1) : Failures d → Fin n) := by
    rintro (e | i) (e' | j) hij
    · exact e.elim
    · exact e.elim
    · exact e'.elim
    · exact congrArg Sum.inr (Subtype.ext hij)
  exact (Fintype.card_le_of_injective _ h₁).trans_eq (Fintype.card_fin n)

end Law

variable [MeasurableSpace E] [BorelSpace E] {α : Measure ℝ} [SigmaFinite α] {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {a b l A B C γ κ r K : ℝ}
  {d : ∀ n, Fin n → ℝ × Bool} {Z : ∀ n, Fin n → E} {β₀ : E} {m : ℕ → E} {J : E → ℝ} {U H : ℝ → ℝ} {e : ℝ → E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The total relative risk is of the order n for bounded coefficients. -/
theorem eventually_exp_neg_mul_le_total (h : Regular d Z β₀ m J a b r K) {β : ℕ → E} {M : ℝ}
    (hβ : ∀ᶠ n in atTop, ‖β n‖ ≤ M) : ∀ᶠ n : ℕ in atTop, ∀ x ≤ b, r*Real.exp (-(K*M))*n ≤
      total (d n) (Z n) (β n) x := by
  filter_upwards [h.risk,hβ] with n hn hM x hx
  refine le_trans ?_ (card_risk_le_total (h.bounded n) (β n) hx)
  have h₁ : Real.exp (-(K*M)) ≤ Real.exp (-(K*‖β n‖)) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hM h.bound_nonneg))
  calc r*Real.exp (-(K*M))*n = r*n*Real.exp (-(K*M)) := by ring
    _ ≤ _ := mul_le_mul hn h₁ (Real.exp_pos _).le (Nat.cast_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] [SigmaFinite α] in
/-- The posterior jumps have the moments of exponential variables with mean 1/R, up to a relative error of order R^(-γ). -/
theorem exists_eventually_abs_total_le_total_rpow (h : Regular d Z β₀ m J a b r K)
    (hI : Intensity α q q₀ a b l A B C γ κ) {β : ℕ → E} {M : ℝ} (hM : 0 ≤ M)
      (hβ : ∀ᶠ n in atTop, ‖β n‖ ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ k : Failures (d n), ∀ j ∈ ({1,2,4} : Finset ℕ),
      |total (d n) (Z n) (β n) (newTimes noTimes (d n) k)^j*∫ s, clip s^j ∂jumpLaw q (d n) (Z n) (β n) k-j.factorial| ≤ D*total (d n) (Z n) (β n) (newTimes noTimes (d n) k)^(-γ) := by
  have hK := h.bound_nonneg
  have h₁ (j : ℕ) :=
      CoxJumps.exists_risk_moments (W := Real.exp (K*M)) (w₀ := Real.exp (-(K*M))) hI.lower_pos
        hI.upper_nonneg hI.constant_nonneg hI.exponent_pos hI.exponent_le hI.singular_nonneg
          (Real.exp_pos _) (Real.exp_le_exp.mpr (by have := mul_nonneg hK hM; linarith)) j
  choose D Y hD hY hm using h₁
  refine ⟨D 1+D 2+D 4,add_nonneg (add_nonneg (hD 1) (hD 2)) (hD 4),?_⟩
  have h₂ : Tendsto (fun n : ℕ => r*Real.exp (-(K*M))*(n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos h.rate_pos (Real.exp_pos _))
  filter_upwards
      [eventually_exp_neg_mul_le_total h hβ,hβ,h₂.eventually_ge_atTop (max (Y 1) (max (Y 2) (Y 4)))]
        with n hn hb hn' k j hj
  cases k with
  | inl e => exact e.elim
  | inr i =>
    change |total (d n) (Z n) (β n) (d n i).1^j*∫ s, clip s^j ∂proportional (sizeKernel q (d n i).1) (fun s => ENNReal.ofReal (jumpWeight rate (d n) (β n,Z n) ((d n i).1,s))) 0-j.factorial| ≤ (D 1+D 2+D 4)*total (d n) (Z n) (β n) (d n i).1^(-γ)
    have hx := h.times n i
    have y₂ := hn'.trans (hn _ hx.2)
    have w₁ : rel (Z n) (β n) i ∈ Icc (Real.exp (-(K*M))) (Real.exp (K*M)) := by
      have g₁ := rel_mem_Icc_exp_neg (h.bounded n) (β n) i
      have g₂ := mul_le_mul_of_nonneg_left hb hK
      exact ⟨(Real.exp_le_exp.mpr (neg_le_neg g₂)).trans g₁.1,g₁.2.trans (Real.exp_le_exp.mpr g₂)⟩
    rw [jump_eq hI.measurable (h.distinct n) (β n) 0 i.2.1]
    generalize total (d n) (Z n) (β n) (d n i).1 = y at *
    have h₃ : Y j ≤ y ∧ D j ≤ D 1+D 2+D 4 := by
      have := hD 1
      have := hD 2
      have := hD 4
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨(le_max_left _ _).trans y₂,by linarith⟩
      · exact ⟨((le_max_left _ _).trans (le_max_right _ _)).trans y₂,by linarith⟩
      · exact ⟨((le_max_right _ _).trans (le_max_right _ _)).trans y₂,by linarith⟩
    have h₄ := hm j (q (d n i).1) (q₀ (d n i).1) (hI.near _ hx) (hI.nonneg _) (hI.lower _ hx) (hI.upper _ hx) _ w₁ y h₃.1 0
    have e₁ : ∫ s, clip s^j ∂CoxJumps.riskJump (q (d n i).1) 0 (rel (Z n) (β n) i) y = ∫ s, s^j ∂CoxJumps.riskJump (q (d n i).1) 0 (rel (Z n) (β n) i) y :=
      integral_congr_ae
        (h₄.1.mono fun s hs => congrArg (fun z : ℝ => z^j) (clip_eq (Ioo_subset_Icc_self hs)))
    rw [e₁]
    have y₀ : 0 ≤ y := (zero_le_one.trans (hY j)).trans h₃.1
    exact h₄.2.trans (mul_le_mul_of_nonneg_right h₃.2 (Real.rpow_nonneg y₀ _))

omit [MeasurableSpace E] [BorelSpace E] [SigmaFinite α] in
/-- The conditions of the limit theorem for independent jumps hold. -/
theorem rates (h : Regular d Z β₀ m J a b r K) (hI : Intensity α q q₀ a b l A B C γ κ) {β : ℕ → E} {M : ℝ} (hM : 0 ≤ M) (hβ : ∀ᶠ n in atTop, ‖β n‖ ≤ M)
    (hU : ∀ t ∈ Icc a b, Tendsto (fun n : ℕ => ∑ i ∈ fails (d n), if (d n i).1 ≤ t then n*(total (d n) (Z n) (β n) (d n i).1^2)⁻¹ else 0) atTop (𝓝 (U t))) :
    ∃ D : ℝ, Rates (laws fun n => jumpLaw q (d n) (Z n) (β n)) (times fun n => newTimes noTimes (d n)) (fun _ _ => true) (fun n i => total (d n) (Z n) (β n) (times (fun n => newTimes noTimes (d n)) n i)) a b (r*Real.exp (-(K*M))) D γ U := by
  obtain ⟨D,hD,hm⟩ := exists_eventually_abs_total_le_total_rpow h hI hM hβ
  refine ⟨D,mul_pos h.rate_pos (Real.exp_pos _),hD,hI.exponent_pos,fun _ _ hu => absurd hu (by decide),?_,?_,fun t ht => ?_⟩
  · filter_upwards [eventually_exp_neg_mul_le_total h hβ] with n hn i _ hi
    exact hn _ hi
  · filter_upwards [hm] with n hn i _ _ j hj
    exact hn _ j hj
  · refine (hU t ht).congr fun n => ?_
    simp only [true_and]
    rw [← sum_failures (h.distinct n) (fun x => (n : ℝ)*(total (d n) (Z n) (β n) x^2)⁻¹) t]
    exact (Equiv.sum_comp (Fintype.equivFin (Failures (d n))).symm fun k => if newTimes noTimes (d n) k ≤ t then (n : ℝ)*(total (d n) (Z n) (β n) (newTimes noTimes (d n) k)^2)⁻¹ else 0).symm

/-- The mean of the Poisson part is of the order 1/n. -/
theorem exists_eventually_toReal_cumulative_le (h : Regular d Z β₀ m J a b r K)
    (hI : Intensity α q q₀ a b l A B C γ κ) {β : ℕ → E} {M : ℝ} (hβ : ∀ᶠ n in atTop, ‖β n‖ ≤ M) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ n : ℕ in atTop, (cumulative (CoxLink.updated α q (d n) (Z n) (β n)) b).toReal ≤ Q/n := by
  have hA := hI.upper_nonneg
  have hC := hI.constant_nonneg
  have hκ := hI.singular_nonneg
  obtain ⟨c,hc⟩ : ∃ c, c = r*Real.exp (-(K*M)) := ⟨_,rfl⟩
  have hc₀ : 0 < c := by rw [hc]; exact mul_pos h.rate_pos (Real.exp_pos _)
  refine ⟨2*(A+C)/c*(α (Iic b)).toReal,by positivity,?_⟩
  have h₂ : Tendsto (fun n : ℕ => c*(n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hc₀
  filter_upwards
      [eventually_exp_neg_mul_le_total h hβ,h₂.eventually_ge_atTop (2*κ+1),eventually_gt_atTop 0]
        with n hn hn' hn₀
  rw [← hc] at hn
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  have h₃ : κ < c*n := by linarith
  refine (toReal_cumulative_le_add hI (d n) (Z n) (β n) h₃ hn).trans ?_
  have h₆ : (A+C)/(c*n-κ) ≤ 2*(A+C)/(c*n) := by
    rw [div_le_div_iff₀ (sub_pos.mpr h₃) (mul_pos hc₀ hn₁)]
    nlinarith [add_nonneg hA hC]
  calc _ ≤ 2*(A+C)/(c*n)*(α (Iic b)).toReal := mul_le_mul_of_nonneg_right h₆ ENNReal.toReal_nonneg
    _ = _ := by field_simp

/-- The conditional posterior mean differs from Breslow's estimator by a term of order n^(-γ), uniformly in time. -/
theorem exists_eventually_abs_integral_conditional_le_rpow (h : Regular d Z β₀ m J a b r K)
    (hI : Intensity α q q₀ a b l A B C γ κ) {β : ℕ → E} {M : ℝ} (hM : 0 ≤ M)
      (hβ : ∀ᶠ n in atTop, ‖β n‖ ≤ M) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ᶠ n : ℕ in atTop, ∀ t ≤ b, |(∫ N, (cumulative N t).toReal ∂conditional α q (d n) (Z n) (β n))-breslow (d n) (Z n) (β n) t| ≤ Q*(n : ℝ)^(-γ) := by
  obtain ⟨D,hD,hm⟩ := exists_eventually_abs_total_le_total_rpow h hI hM hβ
  obtain ⟨Q,hQ,hp⟩ := exists_eventually_toReal_cumulative_le h hI hβ
  obtain ⟨c,hc⟩ : ∃ c, c = r*Real.exp (-(K*M)) := ⟨_,rfl⟩
  have hc₀ : 0 < c := by rw [hc]; exact mul_pos h.rate_pos (Real.exp_pos _)
  refine ⟨D*c^(-γ)*c⁻¹+Q,by positivity,?_⟩
  filter_upwards [hm,hp,eventually_exp_neg_mul_le_total h hβ,eventually_ge_atTop 1] with n hm hp hr
      hn t ht
  rw [← hc] at hr
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hB := ae_jumpLaw_unit_mem_Icc hI.measurable (d n) (Z n) (β n)
  have hf := cumulative_ne_top hI (d n) (Z n) (β n)
  have hν : cumulative (CoxLink.updated α q (d n) (Z n) (β n)) t ≤ cumulative (CoxLink.updated α q (d n) (Z n) (β n)) b := cumulative_mono _ ht
  rw [conditional,integral_processLaw_eq _ _ hB _ (hν.trans_lt hf.lt_top).ne,breslow,
      ← sum_failures (h.distinct n) (fun x => (total (d n) (Z n) (β n) x)⁻¹) t]
  have h₁ : |(∑ k : Failures (d n), if newTimes noTimes (d n) k ≤ t then ∫ s, s ∂jumpLaw q (d n) (Z n) (β n) k else 0)-∑ k : Failures (d n), if newTimes noTimes (d n) k ≤ t then (total (d n) (Z n) (β n) (newTimes noTimes (d n) k))⁻¹ else 0| ≤ D*c^(-γ)*c⁻¹*(n : ℝ)^(-γ) := by
    rw [← Finset.sum_sub_distrib]
    have h₂ : ∀ k ∈ (Finset.univ : Finset (Failures (d n))), |(if newTimes noTimes (d n) k ≤ t then ∫ s, s ∂jumpLaw q (d n) (Z n) (β n) k else 0)-(if newTimes noTimes (d n) k ≤ t then (total (d n) (Z n) (β n) (newTimes noTimes (d n) k))⁻¹ else 0)| ≤ D*(c*n)^(-γ)*(c*n)⁻¹ := fun k _ => by
      by_cases hx : newTimes noTimes (d n) k ≤ t
      · have y₁ := hr _ (hx.trans ht)
        have g₁ := hm k 1 (by decide)
        have e₁ : ∫ s, clip s^1 ∂jumpLaw q (d n) (Z n) (β n) k = ∫ s,
            s ∂jumpLaw q (d n) (Z n) (β n) k :=
              integral_congr_ae ((hB k).mono fun s hs => (pow_one _).trans (clip_eq hs))
        rw [e₁] at g₁
        simp only [pow_one,Nat.factorial_one,Nat.cast_one] at g₁
        rw [ite_eq_left hx,ite_eq_left hx]
        generalize total (d n) (Z n) (β n) (newTimes noTimes (d n) k) = y at *
        generalize ∫ s, s ∂jumpLaw q (d n) (Z n) (β n) k = u at *
        have c₁ : 0 < c*n := mul_pos hc₀ hn₀
        have y₀ := c₁.trans_le y₁
        have e₂ : u-y⁻¹ = (y*u-1)*y⁻¹ := by field_simp
        rw [e₂,abs_mul,abs_of_pos (inv_pos.mpr y₀)]
        exact mul_le_mul (g₁.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos c₁ y₁ (neg_nonpos.mpr hI.exponent_pos.le)) hD)) (inv_anti₀ c₁ y₁) (inv_pos.mpr y₀).le (by positivity)
      · rw [ite_eq_right hx,ite_eq_right hx,sub_self,abs_zero]
        positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h₂).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.mul_rpow hc₀.le hn₀.le]
    have g₂ : (Fintype.card (Failures (d n)) : ℝ) ≤ n := by exact_mod_cast card_failures_le (d n)
    refine (mul_le_mul_of_nonneg_right g₂ (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h₃ : (cumulative (CoxLink.updated α q (d n) (Z n) (β n)) t).toReal ≤ Q*(n : ℝ)^(-γ) := by
    refine ((ENNReal.toReal_mono hf hν).trans hp).trans ?_
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg hI.exponent_le)) hQ
  have h₄ : 0 ≤ (cumulative (CoxLink.updated α q (d n) (Z n) (β n)) t).toReal := ENNReal.toReal_nonneg
  have h₅ := abs_le.mp h₁
  rw [abs_le]
  constructor <;> linarith [h₅.1,h₅.2]

/-- The local coefficients. -/
abbrev coefficient (m : ℕ → E) (v : E) (n : ℕ) : E := m n+(√(n : ℝ))⁻¹ • v

omit [MeasurableSpace E] [BorelSpace E] in
theorem eventually_norm_coefficient_le (h : Regular d Z β₀ m J a b r K) (v : E) : ∀ᶠ n : ℕ in atTop,
    ‖coefficient m v n‖ ≤ ‖β₀‖+1 := by
  have h₁ : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h₂ : Tendsto (coefficient m v) atTop (𝓝 (β₀+(0 : ℝ) • v)) := h.center.add (h₁.smul_const v)
  rw [zero_smul,add_zero] at h₂
  filter_upwards [h₂.norm.eventually (gt_mem_nhds (lt_add_one ‖β₀‖))] with n hn
  exact hn.le

/-- The limit of the centered jumps and of the Poisson part for the local coefficients. -/
theorem centered_limit (h : Regular d Z β₀ m J a b r K) (hI : Intensity α q q₀ a b l A B C γ κ) (hS : Sums d Z β₀ a b U H e) (hab : a ≤ b) (v : E) :
    ∃ L : Measure (LInf (Icc a b)), IsLimit U a b L ∧ WeakConv (fun n => conditional α q (d n) (Z n) (coefficient m v n))
      (hazardProcess (fun n => newTimes noTimes (d n)) (fun n => jumpLaw q (d n) (Z n) (coefficient m v n)) (fun n => CoxLink.updated α q (d n) (Z n) (coefficient m v n)) (fun n => √(n : ℝ)) a b) atTop L := by
  have hβ := eventually_norm_coefficient_le h v
  obtain ⟨D,hR⟩ := rates h hI (by positivity) hβ fun t ht => tendsto_sum_fails h hS v ht
  obtain ⟨L,hL,hK,hm,hw,hp⟩ := hR.exists_limit hab hS.continuous_variance
  refine ⟨L,⟨hL,hK,hm,hp⟩,?_⟩
  obtain ⟨M,hM,hM'⟩ := exists_eventually_toReal_cumulative_le h hI hβ
  have h₁ : Tendsto (fun n : ℕ => √(n : ℝ)*(cumulative (CoxLink.updated α q (d n) (Z n) (coefficient m v n)) b).toReal) atTop (𝓝 0) := by
    have h₂ : Tendsto (fun n : ℕ => M*(√(n : ℝ))⁻¹) atTop (𝓝 0) := by
      have h₃ : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa only [mul_zero] using h₃.const_mul M
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg) ?_ h₂
    filter_upwards [hM',eventually_gt_atTop 0] with n hn hn₀
    have hn₁ : (0 : ℝ) < √n := Real.sqrt_pos.mpr (by exact_mod_cast hn₀)
    refine (mul_le_mul_of_nonneg_left hn hn₁.le).trans (le_of_eq ?_)
    have h₃ : (n : ℝ) = √n*√n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
    calc √(n : ℝ)*(M/n) = √(n : ℝ)*(M/(√n*√n)) := by rw [← h₃]
      _ = _ := by field_simp
  exact weakConv_processLaw (fun n => newTimes noTimes (d n))
      (fun n => jumpLaw q (d n) (Z n) (coefficient m v n))
        (fun n => CoxLink.updated α q (d n) (Z n) (coefficient m v n)) (fun n => √(n : ℝ))
          (fun _ => Real.sqrt_nonneg _)
    (fun n => ae_jumpLaw_unit_mem_Icc hI.measurable (d n) (Z n) _)
      (fun n => cumulative_ne_top hI (d n) (Z n) _) h₁ hw

/-- The posterior process, centered at Breslow's estimator for the coefficient β and scaled by √n. -/
def centered {n : ℕ} (a b : ℝ) (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) (N : Measure (ℝ × ℝ)) : LInf (Icc a b) := toLInf fun t : Icc a b => √(n : ℝ)*((cumulative N t).toReal-breslow d Z β t)

omit [MeasurableSpace E] [BorelSpace E] in
theorem bddAbove_range_norm_sqrt {n : ℕ} (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E)
    {N : Measure (ℝ × ℝ)} (h : cumulative N b ≠ ⊤) :
      BddAbove (range fun t : Icc a b => ‖√(n : ℝ)*((cumulative N t).toReal-breslow d Z β t)‖) := by
  refine ⟨√(n : ℝ)*((cumulative N b).toReal+breslow d Z β b),?_⟩
  rintro _ ⟨t,rfl⟩
  change ‖√(n : ℝ)*((cumulative N t).toReal-breslow d Z β t)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (Real.sqrt_nonneg _)
  · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono h (cumulative_mono N t.2.2)
  · rw [Real.norm_of_nonneg (breslow_nonneg _ _ _ _)]
    exact breslow_mono d Z β t.2.2

/-- The cumulative hazard function is finite under the posterior. -/
theorem ae_cumulative_lt_top (hI : Intensity α q q₀ a b l A B C γ κ) {n : ℕ} (d : Fin n → ℝ × Bool)
    (Z : Fin n → E) (β : E) : ∀ᵐ N ∂conditional α q d Z β, cumulative N b < ⊤ := by
  refine ae_lt_top (measurable_cumulative b) ?_
  rw [conditional,lintegral_cumulative]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun k _ => ?_,cumulative_ne_top hI d Z β⟩
  split_ifs
  · refine ((lintegral_mono_ae
      ((ae_jumpLaw_unit_mem_Icc hI.measurable d Z β k).mono fun s hs => ENNReal.ofReal_le_one.mpr
        hs.2)).trans_lt ?_).ne
    rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.one_lt_top
  · exact ENNReal.zero_ne_top

/-- The function ⟨v,e(t)⟩ on the interval. -/
def drift (a b : ℝ) (e : ℝ → E) (v : E) : LInf (Icc a b) := toLInf fun t : Icc a b => inner ℝ v (e t)

omit [MeasurableSpace E] [BorelSpace E] in
theorem drift_apply (he : ContinuousOn e (Icc a b)) (v : E) (t : Icc a b) : drift a b e v t = inner ℝ v (e t) := by
  refine toLInf_apply (f := fun t : Icc a b => inner ℝ v (e t)) ?_ t
  have h₁ : Continuous fun t : Icc a b => ‖(inner ℝ v (e t) : ℝ)‖ := (continuous_const.inner he.domRestrict).norm
  exact (isCompact_range h₁).bddAbove

/-- GV (2017), Theorem 13.36, p. 427: the limit of the posterior process for the coefficient m_n+v/√n. -/
theorem weakConv_conditional (h : Regular d Z β₀ m J a b r K)
    (hI : Intensity α q q₀ a b l A B C γ κ) (hS : Sums d Z β₀ a b U H e) (hab : a ≤ b)
      (hγ : 1/2 < γ) {L : Measure (LInf (Icc a b))} (hL : IsLimit U a b L) (v : E) :
    WeakConv (fun n => conditional α q (d n) (Z n) (coefficient m v n)) (fun n => centered a b (d n) (Z n) (m n)) atTop (L.map fun z => z-drift a b e v) := by
  obtain ⟨L',hL',hw⟩ := centered_limit h hI hS hab v
  obtain rfl := hL.unique hL'
  have := hL.probability
  have c₁ : Continuous fun z : LInf (Icc a b) => z-drift a b e v := continuous_id.sub continuous_const
  have : IsProbabilityMeasure (L.map fun z => z-drift a b e v) := (Measure.isProbabilityMeasure_map_iff c₁.measurable.aemeasurable).mpr inferInstance
  refine (hw.map c₁).of_distTendstoOuterProb fun ε hε => ?_
  obtain ⟨M,hM,h₁⟩ :=
      exists_eventually_abs_integral_conditional_le_rpow h hI (by positivity)
        (eventually_norm_coefficient_le h v)
  have h₂ : Tendsto (fun n : ℕ => M*(n : ℝ)^(-(γ-1/2))) atTop (𝓝 0) := by
    have h₃ : Tendsto (fun n : ℕ => (n : ℝ)^(-(γ-1/2))) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h₃.const_mul M
  refine tendsto_const_nhds.congr' ?_
  filter_upwards
      [h₁,h₂.eventually (gt_mem_nhds (half_pos hε)),
        eventually_breslow_shift_le h hS hab v (half_pos hε),eventually_gt_atTop 0] with n hn hn' hs
          hn₀
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  refine (measure_mono_null (fun N hN => ?_)
      (ae_iff.mp (ae_cumulative_lt_top hI (d n) (Z n) (coefficient m v n)))).symm
  intro hf
  refine absurd hN (not_lt.mpr (dist_le hε.le fun t => ?_))
  have g₁ : centered a b (d n) (Z n) (m n) N t =
      √(n : ℝ)*((cumulative N t).toReal-breslow (d n) (Z n) (m n) t) :=
        toLInf_apply (bddAbove_range_norm_sqrt (d n) (Z n) (m n) hf.ne) t
  obtain ⟨F,hF⟩ : ∃ F : ℝ → ℝ, F = fun t => ∫ N', (cumulative N' t).toReal ∂conditional α q (d n) (Z n) (coefficient m v n) := ⟨_,rfl⟩
  have g₂ : hazardProcess (fun n => newTimes noTimes (d n)) (fun n => jumpLaw q (d n) (Z n) (coefficient m v n)) (fun n => CoxLink.updated α q (d n) (Z n) (coefficient m v n)) (fun n => √(n : ℝ)) a b n N t = √(n : ℝ)*((cumulative N t).toReal-F t) := by
    rw [hF]
    refine toLInf_apply (f := fun t : Icc a b => √(n : ℝ)*((cumulative N t).toReal-∫ N', (cumulative N' t).toReal ∂conditional α q (d n) (Z n) (coefficient m v n))) ?_ t
    refine ⟨√(n : ℝ)*((cumulative N b).toReal+(M*(n : ℝ)^(-γ)+breslow (d n) (Z n) (coefficient m v n) b)),?_⟩
    rintro _ ⟨t,rfl⟩
    change ‖√(n : ℝ)*((cumulative N t).toReal-_)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (Real.sqrt_nonneg _)
    · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hf.ne (cumulative_mono N t.2.2)
    · have k₁ := abs_le.mp (hn t t.2.2)
      have k₂ := breslow_mono (d n) (Z n) (coefficient m v n) t.2.2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
      linarith [k₁.2]
  have g₃ := hn t t.2.2
  rw [show (∫ N', (cumulative N' t).toReal ∂conditional α q (d n) (Z n) (coefficient m v n)) = F t from (congrFun hF t).symm] at g₃
  have g₄ : |√(n : ℝ)*(breslow (d n) (Z n) (coefficient m v n) t-breslow (d n) (Z n) (m n) t)+inner ℝ v (e t)| ≤ ε/2 := hs t t.2
  have g₅ : |√(n : ℝ)*(F t-breslow (d n) (Z n) (coefficient m v n) t)| ≤ ε/2 := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left g₃ (Real.sqrt_nonneg _)).trans (le_trans (le_of_eq ?_) hn'.le)
    rw [Real.sqrt_eq_rpow,mul_left_comm,← Real.rpow_add hn₁]
    congr 2
    ring
  change |(hazardProcess _ _ _ _ a b n N t-drift a b e v t)-centered a b (d n) (Z n) (m n) N t| ≤ ε
  rw [g₁,g₂,drift_apply hS.continuous_drift]
  rw [show √(n : ℝ)*((cumulative N t).toReal-F t)-inner ℝ v (e t)-√(n : ℝ)*((cumulative N t).toReal-breslow (d n) (Z n) (m n) t) = -(√(n : ℝ)*(F t-breslow (d n) (Z n) (coefficient m v n) t))-(√(n : ℝ)*(breslow (d n) (Z n) (coefficient m v n) t-breslow (d n) (Z n) (m n) t)+inner ℝ v (e t)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith

end NonparametricBayes.CoxConditional
end
