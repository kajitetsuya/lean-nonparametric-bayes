/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxRatio
public import NonparametricBayes.Survival.MonotoneUniform

/-! # The effect of the regression coefficient on Breslow's estimator
GV (2017), Theorem 13.36, p. 427. Breslow's estimator is the sum of 1/R(β,T_i) over the failure times, where R(β,x) is the total relative risk at time x. If the coefficient moves by h/√n, then √n times the change of the estimator converges to -⟨h,e(t)⟩ uniformly in t, where e(t) is the limit of the sums of S(β₀,T_i)/R(β₀,T_i)², and S is the derivative of R.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace NonparametricBayes.CoxDrift
open PartialLikelihood CoxRatio

/-- The change of a reciprocal, to the first order. -/
theorem inverse_first_le {T T' T₀ S s η B : ℝ} (h₀ : 0 < T₀) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (hB : 0 ≤ B) (h₁ : |T-T₀| ≤ η*T₀) (h₂ : |T'-T₀| ≤ η*T₀) (h₃ : |s*(T'-T)-S| ≤ η*T₀)
      (h₄ : |S| ≤ B*T₀) :
    |s*(T'⁻¹-T⁻¹)+S/T₀^2| ≤ 2*(1+3*B)*η*T₀⁻¹ := by
  have a₁ := abs_le.mp h₁
  have a₂ := abs_le.mp h₂
  have g₁ : 3/4*T₀ ≤ T := by nlinarith
  have g₂ : 3/4*T₀ ≤ T' := by nlinarith
  have t₁ : 0 < T := by linarith
  have t₂ : 0 < T' := by linarith
  have g₃ : 9/16*T₀^2 ≤ T*T' := by nlinarith [mul_le_mul g₁ g₂ (by positivity) t₁.le]
  have e : s*(T'⁻¹-T⁻¹)+S/T₀^2 = (S*(T*T'-T₀^2)-(s*(T'-T)-S)*T₀^2)/(T₀^2*(T*T')) := by
    field_simp
    ring
  have g₄ : |T*T'-T₀^2| ≤ 3*η*T₀^2 := by
    have e₁ : T*T'-T₀^2 = (T-T₀)*(T'-T₀)+T₀*(T-T₀)+T₀*(T'-T₀) := by ring
    rw [e₁]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos h₀]
    have := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left h₁ h₀.le
    have := mul_le_mul_of_nonneg_left h₂ h₀.le
    have : η*T₀*(η*T₀) ≤ η*T₀^2 := by
      have := mul_nonneg hη (sq_nonneg T₀)
      nlinarith
    linarith
  have g₅ : |S*(T*T'-T₀^2)-(s*(T'-T)-S)*T₀^2| ≤ (1+3*B)*η*T₀^3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (pow_pos h₀ 2)]
    have := mul_le_mul h₄ g₄ (abs_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_right h₃ (sq_nonneg T₀)
    nlinarith
  rw [e,abs_div,abs_of_pos (show 0 < T₀^2*(T*T') by positivity),div_le_iff₀ (by positivity)]
  have g₆ : 0 ≤ (1+3*B)*η := by positivity
  calc _ ≤ (1+3*B)*η*T₀^3 := g₅
    _ ≤ 2*(1+3*B)*η*T₀⁻¹*(T₀^2*(9/16*T₀^2)) := by
      have e₂ : 2*(1+3*B)*η*T₀⁻¹*(T₀^2*(9/16*T₀^2)) = 9/8*((1+3*B)*η*T₀^3) := by
        field_simp
        ring
      rw [e₂]
      have : 0 ≤ (1+3*B)*η*T₀^3 := by positivity
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g₃ (sq_nonneg _)) (by positivity)

theorem inverse_square_le {T T₀ η : ℝ} (h₀ : 0 < T₀) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (h₁ : |T-T₀| ≤ η*T₀) : |(T^2)⁻¹-(T₀^2)⁻¹| ≤ 4*η*(T₀^2)⁻¹ := by
  have a₁ := abs_le.mp h₁
  have g₁ : 3/4*T₀ ≤ T := by nlinarith
  have t₁ : 0 < T := by linarith
  have g₂ : 9/16*T₀^2 ≤ T^2 := by nlinarith
  have e : (T^2)⁻¹-(T₀^2)⁻¹ = (T₀^2-T^2)*(T^2)⁻¹*(T₀^2)⁻¹ := by field_simp
  have g₃ : |T₀^2-T^2| ≤ 9/4*η*T₀^2 := by
    have e₁ : T₀^2-T^2 = -((T-T₀)*(T+T₀)) := by ring
    have g₄ : |T+T₀| ≤ 9/4*T₀ := by rw [abs_of_pos (by linarith)]; nlinarith
    rw [e₁,abs_neg,abs_mul]
    have := mul_le_mul h₁ g₄ (abs_nonneg _) (by positivity)
    linarith
  rw [e,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos t₁ 2)),abs_of_pos (inv_pos.mpr (pow_pos h₀ 2))]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left g₂ (show 0 ≤ 4*η by positivity)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Fixed
variable {n : ℕ} {d : Fin n → ℝ × Bool} {Z : Fin n → E} {K : ℝ}

/-- The derivative of the total relative risk in the direction v. -/
def slope (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β v : E) (x : ℝ) : ℝ := ∑ i ∈ risk d x, rel Z β i*inner ℝ v (Z i)

theorem slope_le (hZ : ∀ i, ‖Z i‖ ≤ K) (β v : E) (x : ℝ) : |slope d Z β v x| ≤ K*‖v‖*total d Z β x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [total,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_pos (rel_pos Z β i),mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (rel_pos Z β i).le
  rw [mul_comm K]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hZ i) (norm_nonneg _))

/-- The size of the relative errors. -/
def error (K δ B s : ℝ) : ℝ := (Real.exp (K*δ+B/s)-1)*(1+B)+Real.exp (K*δ)*(B^2/s)

theorem abs_rel_le_exp (hZ : ∀ i, ‖Z i‖ ≤ K) (β β₀ : E) {c : ℝ} (hc : K*‖β-β₀‖ ≤ c) (i : Fin n) :
    |rel Z β i-rel Z β₀ i| ≤ (Real.exp c-1)*rel Z β₀ i := by
  have h₁ := rel_le_exp_norm hZ β₀ β i
  have h₂ := rel_le_exp_norm hZ β β₀ i
  rw [norm_sub_rev] at h₂
  have h₃ := Real.exp_le_exp.mpr hc
  have p := rel_pos Z β₀ i
  have p' := rel_pos Z β i
  have h₄ : rel Z β i ≤ Real.exp c*rel Z β₀ i := h₁.trans (mul_le_mul_of_nonneg_right h₃ p.le)
  have h₅ : rel Z β₀ i ≤ Real.exp c*rel Z β i := h₂.trans (mul_le_mul_of_nonneg_right h₃ p'.le)
  have h₆ : 1 ≤ Real.exp c := Real.one_le_exp ((mul_nonneg ((norm_nonneg _).trans (hZ i)) (norm_nonneg _)).trans hc)
  refine abs_le.mpr ⟨?_,by linarith⟩
  rcases le_or_gt (rel Z β₀ i) (rel Z β i) with h | h
  · nlinarith
  · nlinarith

theorem abs_total_le_exp (hZ : ∀ i, ‖Z i‖ ≤ K) (β β₀ : E) {c : ℝ} (hc : K*‖β-β₀‖ ≤ c) (x : ℝ) :
    |total d Z β x-total d Z β₀ x| ≤ (Real.exp c-1)*total d Z β₀ x := by
  rw [total,total,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => abs_rel_le_exp hZ β β₀ hc i)

/-- The scaled change of the total relative risk is close to its derivative at β₀. -/
theorem abs_total_le_error (hZ : ∀ i, ‖Z i‖ ≤ K) (β₀ m h : E) {δ s : ℝ} (hK : 0 ≤ K) (hs : 0 < s)
    (hδ : ‖m-β₀‖ ≤ δ) (hB : K*‖h‖ ≤ s) (x : ℝ) :
    |s*(total d Z (m+s⁻¹ • h) x-total d Z m x)-slope d Z β₀ h x| ≤ error K δ (K*‖h‖) s*total d Z β₀ x := by
  obtain ⟨B,hB₀⟩ : ∃ B, B = K*‖h‖ := ⟨_,rfl⟩
  have hB₁ : 0 ≤ B := by rw [hB₀]; positivity
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hδ
  rw [← hB₀] at hB ⊢
  rw [total,total,total,slope,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨u,hu⟩ : ∃ u : ℝ, u = inner ℝ h (Z i) := ⟨_,rfl⟩
  have hu' : |u| ≤ B := by
    rw [hu,hB₀,mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hZ i) (norm_nonneg _))
  have h₁ : |u/s| ≤ 1 := by
    rw [abs_div,abs_of_pos hs,div_le_one hs]
    exact hu'.trans hB
  have h₂ := Real.abs_exp_sub_one_sub_id_le h₁
  have h₃ : |s*(Real.exp (u/s)-1)-u| ≤ B^2/s := by
    have e : s*(Real.exp (u/s)-1)-u = s*(Real.exp (u/s)-1-u/s) := by field_simp
    rw [e,abs_mul,abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left h₂ hs.le).trans ?_
    have e' : s*(u/s)^2 = u^2/s := by field_simp
    rw [e']
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_of_nonneg hB₁])) hs.le
  have p := rel_pos Z β₀ i
  have p' := rel_pos Z m i
  have k₁ : K*‖m-β₀‖ ≤ K*δ := mul_le_mul_of_nonneg_left hδ hK
  have h₄ := abs_rel_le_exp hZ m β₀ k₁ i
  have h₅ : rel Z m i ≤ Real.exp (K*δ)*rel Z β₀ i :=
      (rel_le_exp_norm hZ β₀ m i).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr k₁) p.le)
  have e : s*(rel Z (m+s⁻¹ • h) i-rel Z m i)-rel Z β₀ i*u = rel Z m i*(s*(Real.exp (u/s)-1)-u)+(rel Z m i-rel Z β₀ i)*u := by
    rw [rel_line_eq,← hu,inv_mul_eq_div]
    ring
  rw [← hu,e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos p']
  have h₆ := mul_le_mul h₅ h₃ (abs_nonneg _) (by positivity)
  have h₇ : abs (rel Z m i-rel Z β₀ i)*|u| ≤ (Real.exp (K*δ)-1)*rel Z β₀ i*B := mul_le_mul h₄ hu' (abs_nonneg _) ((abs_nonneg _).trans h₄)
  have h₈ : Real.exp (K*δ) ≤ Real.exp (K*δ+B/s) := Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  have h₉ : 1 ≤ Real.exp (K*δ) := Real.one_le_exp (by positivity)
  have h₁₀ : (Real.exp (K*δ)-1)*B ≤ (Real.exp (K*δ+B/s)-1)*(1+B) := mul_le_mul (by linarith) (by linarith) hB₁ (by linarith)
  have h₁₁ := mul_le_mul_of_nonneg_right h₁₀ p.le
  rw [error]
  linarith

theorem error_bounds {δ B s : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hs : 0 < s) : Real.exp (K*δ+B/s)-1 ≤ error K δ B s ∧ Real.exp (K*δ)-1 ≤ error K δ B s ∧ 0 ≤ error K δ B s := by
  have h₁ : 1 ≤ Real.exp (K*δ) := Real.one_le_exp (by positivity)
  have h₂ : Real.exp (K*δ) ≤ Real.exp (K*δ+B/s) := Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  have h₃ : 0 ≤ Real.exp (K*δ)*(B^2/s) := by positivity
  have h₄ : 0 ≤ (Real.exp (K*δ+B/s)-1)*B := mul_nonneg (by linarith) hB
  have e : error K δ B s = (Real.exp (K*δ+B/s)-1)+(Real.exp (K*δ+B/s)-1)*B+Real.exp (K*δ)*(B^2/s) := by rw [error]; ring
  rw [e]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem local_norm_le (β₀ m h : E) {δ s : ℝ} (hK : 0 ≤ K) (hs : 0 < s) (hδ : ‖m-β₀‖ ≤ δ) :
    K*‖m+s⁻¹ • h-β₀‖ ≤ K*δ+K*‖h‖/s := by
  have h₁ : ‖m+s⁻¹ • h-β₀‖ ≤ δ+‖h‖/s := by
    have e : m+s⁻¹ • h-β₀ = (m-β₀)+s⁻¹ • h := by abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add hδ (le_of_eq ?_))
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hs,inv_mul_eq_div]
  calc _ ≤ K*(δ+‖h‖/s) := mul_le_mul_of_nonneg_left h₁ hK
    _ = _ := by ring

/-- The change of the reciprocal of the total relative risk for a local change of the coefficient. -/
theorem abs_inv_total_le (hZ : ∀ i, ‖Z i‖ ≤ K) (β₀ m h : E) {δ s : ℝ} (hK : 0 ≤ K) (hs : 0 < s)
    (hδ : ‖m-β₀‖ ≤ δ) (hB : K*‖h‖ ≤ s) (hη : error K δ (K*‖h‖) s ≤ 1/4) {x : ℝ}
      (hx : 0 < total d Z β₀ x) :
    |s*((total d Z (m+s⁻¹ • h) x)⁻¹-(total d Z m x)⁻¹)+slope d Z β₀ h x/total d Z β₀ x^2| ≤ 2*(1+3*(K*‖h‖))*error K δ (K*‖h‖) s*(total d Z β₀ x)⁻¹ := by
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hB₁ : 0 ≤ K*‖h‖ := by positivity
  obtain ⟨g₁,g₂,g₃⟩ := error_bounds hK hδ₀ hB₁ hs
  have h₁ :=
      (abs_total_le_exp (d := d) hZ m β₀ (mul_le_mul_of_nonneg_left hδ hK) x).trans
        (mul_le_mul_of_nonneg_right g₂ hx.le)
  have h₂ :=
      (abs_total_le_exp (d := d) hZ (m+s⁻¹ • h) β₀ (local_norm_le β₀ m h hK hs hδ) x).trans
        (mul_le_mul_of_nonneg_right g₁ hx.le)
  exact inverse_first_le hx g₃ hη hB₁ h₁ h₂ (abs_total_le_error hZ β₀ m h hK hs hδ hB x)
      (slope_le hZ β₀ h x)

end Fixed

/-- The limits of the sums over the failure times. -/
structure Sums (d : ∀ n, Fin n → ℝ × Bool) (Z : ∀ n, Fin n → E) (β₀ : E) (a b : ℝ) (U H : ℝ → ℝ) (e : ℝ → E) : Prop where
  variance : ∀ t ∈ Icc a b, Tendsto (fun n : ℕ => ∑ i ∈ fails (d n), if (d n i).1 ≤ t then n*(total (d n) (Z n) β₀ (d n i).1^2)⁻¹ else 0) atTop (𝓝 (U t))
  hazard : ∀ t ∈ Icc a b, Tendsto (fun n : ℕ => ∑ i ∈ fails (d n), if (d n i).1 ≤ t then (total (d n) (Z n) β₀ (d n i).1)⁻¹ else 0) atTop (𝓝 (H t))
  drift : ∀ v, ∀ t ∈ Icc a b, Tendsto (fun n : ℕ => ∑ i ∈ fails (d n), if (d n i).1 ≤ t then slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2 else 0) atTop (𝓝 (inner ℝ v (e t)))
  continuous_variance : ContinuousOn U (Icc a b)
  continuous_hazard : ContinuousOn H (Icc a b)
  continuous_drift : ContinuousOn e (Icc a b)

variable {d : ∀ n, Fin n → ℝ × Bool} {Z : ∀ n, Fin n → E} {β₀ : E} {m : ℕ → E} {J : E → ℝ} {a b r K : ℝ} {U H : ℝ → ℝ} {e : ℝ → E}

theorem sum_mono {n : ℕ} (d : Fin n → ℝ × Bool) {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) : Monotone fun t => ∑ i ∈ fails d, if (d i).1 ≤ t then f i else 0 := fun s t hst => Finset.sum_le_sum fun i _ => by
  by_cases h : (d i).1 ≤ s
  · rw [ite_eq_left h,ite_eq_left (h.trans hst)]
  · rw [ite_eq_right h]
    split_ifs
    · exact hf i
    · exact le_rfl

/-- The sums for the drift converge uniformly in time. -/
theorem Sums.eventually_abs_sum_fails_le (h : Sums d Z β₀ a b U H e) (hZ : ∀ n i, ‖Z n i‖ ≤ K)
    (hab : a ≤ b) (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc a b, |(∑ i ∈ fails (d n), if (d n i).1 ≤ t then slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2 else 0)-inner ℝ v (e t)| ≤ ε := by
  obtain ⟨B,hB⟩ : ∃ B, B = K*‖v‖ := ⟨_,rfl⟩
  have hc : ContinuousOn (fun t => (inner ℝ v (e t) : ℝ)) (Icc a b) := continuousOn_const.inner h.continuous_drift
  have e₁ (n : ℕ) (t : ℝ) : (∑ i ∈ fails (d n), if (d n i).1 ≤ t then slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2+B*(total (d n) (Z n) β₀ (d n i).1)⁻¹ else 0) = (∑ i ∈ fails (d n), if (d n i).1 ≤ t then slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2 else 0)+B*∑ i ∈ fails (d n), if (d n i).1 ≤ t then (total (d n) (Z n) β₀ (d n i).1)⁻¹ else 0 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · rw [mul_zero,add_zero]
  have h₁ :=
      MonotoneUniform.eventually_polya_le hab
        (fun n =>
          (sum_mono (d n)
            (f := fun i => slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀
              (d n i).1^2+B*(total (d n) (Z n) β₀ (d n i).1)⁻¹) fun i => by
    have p := total_pos (d n) (Z n) β₀ i
    have g := (abs_le.mp (slope_le (d := d n) (hZ n) β₀ v (d n i).1)).1
    rw [← hB] at g
    have e₂ : slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2+B*(total (d n) (Z n) β₀ (d n i).1)⁻¹ = (slope (d n) (Z n) β₀ v (d n i).1+B*total (d n) (Z n) β₀ (d n i).1)/total (d n) (Z n) β₀ (d n i).1^2 := by field_simp
    change 0 ≤ slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2+B*(total (d n) (Z n) β₀ (d n i).1)⁻¹
    rw [e₂]
    exact div_nonneg (by linarith) (sq_nonneg _)).monotoneOn _) (hc.add (h.continuous_hazard.const_mul B)) (fun t ht => by
      simp only [e₁]
      exact (h.drift v t ht).add ((h.hazard t ht).const_mul B)) (half_pos hε)
  have h₂ :=
      MonotoneUniform.eventually_polya_le hab
        (fun n =>
          (sum_mono (d n) (f := fun i => (total (d n) (Z n) β₀ (d n i).1)⁻¹) fun i =>
            (inv_pos.mpr (total_pos (d n) (Z n) β₀ i)).le).monotoneOn _) h.continuous_hazard
              h.hazard (show 0 < ε/(2*(|B|+1)) by positivity)
  filter_upwards [h₁,h₂] with n g₁ g₂ t ht
  have k₁ := g₁ t ht
  have k₂ := g₂ t ht
  simp only [e₁,Pi.add_apply] at k₁
  generalize (∑ i ∈ fails (d n), if (d n i).1 ≤ t then slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2 else 0) = u₁ at *
  generalize (∑ i ∈ fails (d n), if (d n i).1 ≤ t then (total (d n) (Z n) β₀ (d n i).1)⁻¹ else 0) = u₂ at *
  have k₃ : |B*(u₂-H t)| ≤ ε/2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left k₂ (abs_nonneg B)).trans ?_
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg B]
  have e₃ : u₁-inner ℝ v (e t) = (u₁+B*u₂-(inner ℝ v (e t)+B*H t))-B*(u₂-H t) := by ring
  rw [e₃]
  refine (abs_sub _ _).trans ?_
  linarith

theorem error_tendsto {δ s : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hs : Tendsto s atTop atTop) (K B : ℝ) : Tendsto (fun n => error K (δ n) B (s n)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n => B/s n) atTop (𝓝 0) := hs.const_div_atTop B
  have h₂ : Tendsto (fun n => B^2/s n) atTop (𝓝 0) := hs.const_div_atTop (B^2)
  have h₃ : Tendsto (fun n => K*δ n) atTop (𝓝 0) := by simpa only [mul_zero] using hδ.const_mul K
  have h₄ : Tendsto (fun n => Real.exp (K*δ n+B/s n)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp (h₃.add h₁)
    rwa [add_zero,Real.exp_zero] at this
  have h₅ : Tendsto (fun n => Real.exp (K*δ n)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp h₃
    rwa [Real.exp_zero] at this
  have h₆ := ((h₄.sub_const 1).mul_const (1+B)).add (h₅.mul h₂)
  rw [sub_self,zero_mul,mul_zero,add_zero] at h₆
  exact h₆

/-- The local coefficients are close to the true coefficient, with explicit relative errors. -/
theorem local_error (h : Regular d Z β₀ m J a b r K) (v : E) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, 0 < √(n : ℝ) ∧ K*‖v‖ ≤ √(n : ℝ) ∧ error K ‖m n-β₀‖ (K*‖v‖) √(n : ℝ) ≤ η := by
  have h₁ : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n => ‖m n-β₀‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp h.center
  filter_upwards [h₁.eventually_gt_atTop 0,h₁.eventually_ge_atTop (K*‖v‖),(error_tendsto h₂ h₁ K (K*‖v‖)).eventually (gt_mem_nhds hη)] with n a₁ a₂ a₃
  exact ⟨a₁,a₂,a₃.le⟩

/-- A lower bound for the total relative risk at the failure times. -/
theorem eventually_exp_le_total (h : Regular d Z β₀ m J a b r K) : ∀ᶠ n : ℕ in atTop, ∀ i,
    r*Real.exp (-(K*‖β₀‖))*n ≤ total (d n) (Z n) β₀ (d n i).1 := by
  filter_upwards [h.risk] with n hn i
  refine le_trans ?_ (CoxDensity.card_risk_le_total (h.bounded n) β₀ (h.times n i).2)
  calc r*Real.exp (-(K*‖β₀‖))*n = r*n*Real.exp (-(K*‖β₀‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le

/-- The effect of a local change of the coefficient on Breslow's estimator. -/
theorem eventually_breslow_shift_le (h : Regular d Z β₀ m J a b r K) (hS : Sums d Z β₀ a b U H e)
    (hab : a ≤ b) (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc a b, |√(n : ℝ)*((∑ i ∈ fails (d n), if (d n i).1 ≤ t then (total (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v) (d n i).1)⁻¹ else 0)-∑ i ∈ fails (d n), if (d n i).1 ≤ t then (total (d n) (Z n) (m n) (d n i).1)⁻¹ else 0)+inner ℝ v (e t)| ≤ ε := by
  have hK := h.bound_nonneg
  obtain ⟨c,hc⟩ : ∃ c, c = r*Real.exp (-(K*‖β₀‖)) := ⟨_,rfl⟩
  have hc₀ : 0 < c := by rw [hc]; exact mul_pos h.rate_pos (Real.exp_pos _)
  obtain ⟨M,hM⟩ : ∃ M, M = 2*(1+3*(K*‖v‖)) := ⟨_,rfl⟩
  have hM₀ : 0 < M := by rw [hM]; positivity
  filter_upwards
      [local_error h v (show 0 < min (1/4) (c*ε/(2*M)) by positivity),eventually_exp_le_total h,
        hS.eventually_abs_sum_fails_le h.bounded hab v (half_pos hε),eventually_gt_atTop 0] with n
          h₁ h₂ h₃ hn t ht
  obtain ⟨a₁,a₂,a₃⟩ := h₁
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn
  have a₄ := a₃.trans (min_le_left _ _)
  have a₅ := a₃.trans (min_le_right _ _)
  have a₆ := (error_bounds hK (norm_nonneg (m n-β₀)) (show 0 ≤ K*‖v‖ by positivity) a₁).2.2
  have k₁ (i : Fin n) : |(if (d n i).1 ≤ t then √(n : ℝ)*((total (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v) (d n i).1)⁻¹-(total (d n) (Z n) (m n) (d n i).1)⁻¹)+slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2 else 0)| ≤ ε/(2*n) := by
    split_ifs
    · refine (abs_inv_total_le (h.bounded n) β₀ (m n) v hK a₁ le_rfl a₂ a₄
        (total_pos _ _ _ i)).trans ?_
      have b₁ : (total (d n) (Z n) β₀ (d n i).1)⁻¹ ≤ (c*n)⁻¹ := inv_anti₀ (by positivity) (by rw [hc]; exact h₂ i)
      rw [← hM]
      calc _ ≤ M*(c*ε/(2*M))*(c*n)⁻¹ := mul_le_mul (mul_le_mul_of_nonneg_left a₅ hM₀.le) b₁ (inv_pos.mpr (total_pos _ _ _ i)).le (by positivity)
        _ = _ := by field_simp
    · rw [abs_zero]
      positivity
  have k₂ : |∑ i ∈ fails (d n), (if (d n i).1 ≤ t then √(n : ℝ)*((total (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v) (d n i).1)⁻¹-(total (d n) (Z n) (m n) (d n i).1)⁻¹)+slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2 else 0)| ≤ ε/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => k₁ i).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    have b₂ : ((fails (d n)).card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    calc _ ≤ (n : ℝ)*(ε/(2*n)) := mul_le_mul_of_nonneg_right b₂ (by positivity)
      _ = _ := by field_simp
  have e₁ : (∑ i ∈ fails (d n), (if (d n i).1 ≤ t then √(n : ℝ)*((total (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v) (d n i).1)⁻¹-(total (d n) (Z n) (m n) (d n i).1)⁻¹)+slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2 else 0)) =
      √(n : ℝ)*((∑ i ∈ fails (d n), if (d n i).1 ≤ t then (total (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v) (d n i).1)⁻¹ else 0)-∑ i ∈ fails (d n), if (d n i).1 ≤ t then (total (d n) (Z n) (m n) (d n i).1)⁻¹ else 0)+∑ i ∈ fails (d n), if (d n i).1 ≤ t then slope (d n) (Z n) β₀ v (d n i).1/total (d n) (Z n) β₀ (d n i).1^2 else 0 := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · rw [sub_self,mul_zero,add_zero]
  rw [e₁] at k₂
  have k₃ := h₃ t ht
  rw [abs_le] at k₂ k₃ ⊢
  constructor <;> linarith [k₂.1,k₂.2,k₃.1,k₃.2]

/-- The sums for the variance function have the same limit at the local coefficients. -/
theorem tendsto_sum_fails (h : Regular d Z β₀ m J a b r K) (hS : Sums d Z β₀ a b U H e) (v : E)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun n : ℕ => ∑ i ∈ fails (d n), if (d n i).1 ≤ t then n*(total (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v) (d n i).1^2)⁻¹ else 0) atTop (𝓝 (U t)) := by
  have hK := h.bound_nonneg
  have h₀ := hS.variance t ht
  refine tendsto_of_tendsto_of_dist h₀ ?_
  refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
  have h₁ := h₀.eventually (gt_mem_nhds (lt_add_one (U t)))
  obtain ⟨M,hM⟩ : ∃ M, M = 4*(|U t|+1) := ⟨_,rfl⟩
  have hM₀ : 0 < M := by rw [hM]; positivity
  refine eventually_atTop.mp ?_ |>.imp fun N hN n hn => hN n hn.le
  filter_upwards [local_error h v (show 0 < min (1/4) (ε/(2*M)) by positivity),h₁] with n h₂ h₃
  obtain ⟨a₁,a₂,a₃⟩ := h₂
  have a₄ := a₃.trans (min_le_left _ _)
  have a₅ := a₃.trans (min_le_right _ _)
  obtain ⟨g₁,-,g₃⟩ := error_bounds hK (norm_nonneg (m n-β₀)) (show 0 ≤ K*‖v‖ by positivity) a₁
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,Real.dist_eq,← Finset.sum_sub_distrib]
  have k₁ : ∀ i ∈ fails (d n), |(if (d n i).1 ≤ t then n*(total (d n) (Z n) β₀ (d n i).1^2)⁻¹ else 0)-(if (d n i).1 ≤ t then n*(total (d n) (Z n) (m n+(√(n : ℝ))⁻¹ • v) (d n i).1^2)⁻¹ else 0)| ≤ 4*(ε/(2*M))*if (d n i).1 ≤ t then n*(total (d n) (Z n) β₀ (d n i).1^2)⁻¹ else 0 := fun i _ => by
    split_ifs
    · have p := total_pos (d n) (Z n) β₀ i
      have b₁ :=
          inverse_square_le p g₃ a₄
            ((abs_total_le_exp (d := d n) (h.bounded n) _ β₀ (local_norm_le β₀ (m n) v hK a₁ le_rfl)
              (d n i).1).trans (mul_le_mul_of_nonneg_right g₁ p.le))
      rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),abs_sub_comm]
      have b₂ : 4*error K ‖m n-β₀‖ (K*‖v‖) √(n : ℝ)*(total (d n) (Z n) β₀ (d n i).1^2)⁻¹ ≤ 4*(ε/(2*M))*(total (d n) (Z n) β₀ (d n i).1^2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ (n : ℝ)*(4*(ε/(2*M))*(total (d n) (Z n) β₀ (d n i).1^2)⁻¹) := mul_le_mul_of_nonneg_left (b₁.trans b₂) (Nat.cast_nonneg n)
        _ = _ := by ring
    · rw [sub_self,abs_zero,mul_zero]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum k₁)) ?_
  rw [← Finset.mul_sum]
  have k₂ : (∑ i ∈ fails (d n), if (d n i).1 ≤ t then n*(total (d n) (Z n) β₀ (d n i).1^2)⁻¹ else 0) ≤ |U t|+1 := h₃.le.trans (by linarith [le_abs_self (U t)])
  calc _ ≤ 4*(ε/(2*M))*(|U t|+1) := mul_le_mul_of_nonneg_left k₂ (by positivity)
    _ = ε/2 := by
      rw [hM]
      field_simp
    _ < ε := half_lt_self hε

end NonparametricBayes.CoxDrift
end
