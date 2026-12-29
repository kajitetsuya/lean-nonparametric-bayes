/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.JumpProcess

/-! # Moments of posterior jumps in a triangular array
Used for GV (2017), Theorem 13.23, p. 417. The jump of a failure with y observations at risk has the moments of an exponential variable with mean 1/y, up to a relative error of order y^(-α). If y is at least of order n and the sums of n/y² converge, then the conditions of the central limit theorem for independent jumps hold, and the sum of the means is close to the sum of 1/y.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.JumpAsymptotics
open JumpProcess

/-- The conditions on the jumps of the rows. The observations with u = true are failures, x is the time, and y is the number at risk. -/
structure Rates {m : ℕ → ℕ} (P : ∀ n, Fin (m n) → Measure ℝ) (x : ∀ n, Fin (m n) → ℝ) (u : ∀ n, Fin (m n) → Bool) (y : ∀ n, Fin (m n) → ℝ) (a b r D α : ℝ) (U : ℝ → ℝ) : Prop where
  rate_pos : 0 < r
  bound_nonneg : 0 ≤ D
  exponent_pos : 0 < α
  censored : ∀ n i, u n i = false → P n i = Measure.dirac 0
  risk : ∀ᶠ n : ℕ in atTop, ∀ i, u n i = true → x n i ≤ b → r*n ≤ y n i
  moments : ∀ᶠ n : ℕ in atTop, ∀ i, u n i = true → x n i ≤ b → ∀ k ∈ ({1,2,4} : Finset ℕ), |y n i^k*∫ s, clip s^k ∂P n i-k.factorial| ≤ D*y n i^(-α)
  sums : ∀ t ∈ Icc a b, Tendsto (fun n : ℕ => ∑ i, if u n i = true ∧ x n i ≤ t then (n : ℝ)/y n i^2 else 0) atTop (𝓝 (U t))

variable {m : ℕ → ℕ} {P : ∀ n, Fin (m n) → Measure ℝ} [∀ n i, IsProbabilityMeasure (P n i)] {x : ∀ n, Fin (m n) → ℝ} {u : ∀ n, Fin (m n) → Bool} {y : ∀ n, Fin (m n) → ℝ} {a b r D α : ℝ} {U : ℝ → ℝ}

theorem dirac_moment_eq_zero {k : ℕ} (hk : k ≠ 0) : ∫ s, clip s^k ∂(Measure.dirac (0 : ℝ)) = 0 := by
  rw [integral_dirac,clip_eq ⟨le_rfl,zero_le_one⟩,zero_pow hk]

omit [∀ n i, IsProbabilityMeasure (P n i)] in
theorem Rates.tendsto_vanish (h : Rates P x u y a b r D α U) :
    Tendsto (fun n : ℕ => (r*(n : ℝ))^(-α)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop h.exponent_pos).comp (tendsto_natCast_atTop_atTop.const_mul_atTop h.rate_pos)

omit [∀ n i, IsProbabilityMeasure (P n i)] in
/-- Sums with weights n/y² and terms that converge uniformly. -/
theorem Rates.tendsto_weighted (h : Rates P x u y a b r D α U) {v : ∀ n, Fin (m n) → ℝ} {E ρ : ℝ}
    (hE : 0 ≤ E) (hv : ∀ᶠ n : ℕ in atTop, ∀ i, u n i = true → x n i ≤ b → |v n i-ρ| ≤ E*y n i^(-α))
      {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun n : ℕ => ∑ i, if u n i = true ∧ x n i ≤ t then (n : ℝ)/y n i^2*v n i else 0) atTop (𝓝 (ρ*U t)) := by
  have h₁ := h.sums t ht
  have h₂ : Tendsto (fun n : ℕ => E*(r*(n : ℝ))^(-α)*∑ i, if u n i = true ∧ x n i ≤ t then (n : ℝ)/y n i^2 else 0) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (h.tendsto_vanish.const_mul E).mul h₁
  have h₃ : Tendsto (fun n : ℕ => (∑ i, if u n i = true ∧ x n i ≤ t then (n : ℝ)/y n i^2*v n i else 0)-ρ*∑ i, if u n i = true ∧ x n i ≤ t then (n : ℝ)/y n i^2 else 0) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h₂
    filter_upwards [hv,h.risk,eventually_gt_atTop 0] with n hn hr hn₀
    have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : u n i = true ∧ x n i ≤ t
    · simp only [ite_eq_left hi]
      have hb := hi.2.trans ht.2
      have y₁ := hr i hi.1 hb
      have r₁ : 0 < r*n := mul_pos h.rate_pos hn₁
      have w₀ : 0 ≤ (n : ℝ)/y n i^2 := by positivity
      have y₂ : y n i^(-α) ≤ (r*n)^(-α) := Real.rpow_le_rpow_of_nonpos r₁ y₁ (neg_nonpos.mpr h.exponent_pos.le)
      rw [show (n : ℝ)/y n i^2*v n i-ρ*((n : ℝ)/y n i^2) = (n : ℝ)/y n i^2*(v n i-ρ) by ring,Real.norm_eq_abs,abs_mul,abs_of_nonneg w₀,mul_comm]
      exact mul_le_mul_of_nonneg_right ((hn i hi.1 hb).trans (mul_le_mul_of_nonneg_left y₂ hE)) w₀
    · simp only [ite_eq_right hi,mul_zero,sub_self,norm_zero,le_refl]
  have h₄ := h₃.add (h₁.const_mul ρ)
  simpa only [sub_add_cancel,zero_add] using h₄

omit [∀ n i, IsProbabilityMeasure (P n i)] in
theorem Rates.tendsto_energy (h : Rates P x u y a b r D α U) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun n => energy P x (fun n => √(n : ℝ)) n t) atTop (𝓝 (2*U t)) := by
  have h₁ : ∀ᶠ n : ℕ in atTop, ∀ i, u n i = true → x n i ≤ b → |y n i^2*∫ s, clip s^2 ∂P n i-2| ≤ D*y n i^(-α) := h.moments.mono fun n hn i hi hb => by
    have := hn i hi hb 2 (by decide)
    rwa [Nat.factorial_two,Nat.cast_ofNat] at this
  refine (h.tendsto_weighted h.bound_nonneg h₁ ht).congr' ?_
  filter_upwards [h.risk,eventually_gt_atTop 0] with n hr hn₀
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x n i ≤ t
  · cases hu : u n i with
    | true =>
      have y₁ : 0 < y n i := (mul_pos h.rate_pos hn₁).trans_le (hr i hu (hx.trans ht.2))
      simp only [hx,and_true,ite_true,Real.sq_sqrt hn₁.le]
      field_simp
    | false => simp only
                 [h.censored n i hu,Bool.false_eq_true,false_and,ite_false,hx,ite_true,
                   dirac_moment_eq_zero two_ne_zero,mul_zero]
  · simp only [hx,and_false,ite_false]

theorem variance_eq (Q : Measure ℝ) [IsProbabilityMeasure Q] : ∫ y, (clip y-∫ z, clip z ∂Q)^2 ∂Q = (∫ y, clip y^2 ∂Q)-(∫ y, clip y ∂Q)^2 := by
  have i₁ : Integrable clip Q := by simpa only [pow_one] using integrable_clip Q 1
  have i₂ := integrable_clip Q 2
  have e (y : ℝ) : (clip y-∫ z, clip z ∂Q)^2 = clip y^2-2*(∫ z, clip z ∂Q)*clip y+(∫ z, clip z ∂Q)^2 := by ring
  simp only [e]
  have i₃ : Integrable (fun y => clip y^2-2*(∫ z, clip z ∂Q)*clip y) Q := i₂.sub (i₁.const_mul _)
  rw [integral_add i₃ (integrable_const _),integral_sub i₂ (i₁.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
  ring

theorem Rates.tendsto_spread (h : Rates P x u y a b r D α U) {t : ℝ} (ht : t ∈ Icc a b) :
    Tendsto (fun n => spread P x (fun n => √(n : ℝ)) n t) atTop (𝓝 (U t)) := by
  have hv := h.tendsto_vanish.eventually (ge_mem_nhds zero_lt_one)
  have h₁ : ∀ᶠ n : ℕ in atTop, ∀ i, u n i = true → x n i ≤ b → |y n i^2*((∫ s, clip s^2 ∂P n i)-(∫ s, clip s ∂P n i)^2)-1| ≤ (3*D+D^2)*y n i^(-α) := by
    filter_upwards [h.moments,h.risk,hv,eventually_gt_atTop 0] with n hn hr hv hn₀ i hi hb
    have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
    have r₁ : 0 < r*n := mul_pos h.rate_pos hn₁
    have y₁ := hr i hi hb
    have y₂ : y n i^(-α) ≤ 1 := (Real.rpow_le_rpow_of_nonpos r₁ y₁ (neg_nonpos.mpr h.exponent_pos.le)).trans hv
    have y₃ : 0 ≤ y n i^(-α) := Real.rpow_nonneg (r₁.le.trans y₁) _
    have e₂ := hn i hi hb 2 (by decide)
    have e₁ := hn i hi hb 1 (by decide)
    rw [Nat.factorial_two,Nat.cast_ofNat] at e₂
    simp only [pow_one,Nat.factorial_one,Nat.cast_one] at e₁
    generalize y n i^(-α) = w at *
    generalize ∫ s, clip s^2 ∂P n i = q at *
    generalize ∫ s, clip s ∂P n i = p at *
    have hD := h.bound_nonneg
    have e₃ : |(y n i*p-1)^2| ≤ D^2*w := by
      rw [abs_pow]
      calc |y n i*p-1|^2 ≤ (D*w)^2 := pow_le_pow_left₀ (abs_nonneg _) e₁ 2
        _ = D^2*(w*w) := by ring
        _ ≤ D^2*(w*1) := by gcongr
        _ = _ := by ring
    rw [show y n i^2*(q-p^2)-1 = (y n i^2*q-2)-2*(y n i*p-1)-(y n i*p-1)^2 by ring]
    have a₁ := abs_le.mp e₁
    have a₂ := abs_le.mp e₂
    have a₃ := abs_le.mp e₃
    rw [abs_le]
    constructor <;> nlinarith [a₁.1,a₁.2,a₂.1,a₂.2,a₃.1,a₃.2]
  have hD := h.bound_nonneg
  have h₂ := h.tendsto_weighted (E := 3*D+D^2) (by positivity) h₁ ht
  rw [one_mul] at h₂
  refine h₂.congr' ?_
  filter_upwards [h.risk,eventually_gt_atTop 0] with n hr hn₀
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [variance_eq]
  by_cases hx : x n i ≤ t
  · cases hu : u n i with
    | true =>
      have y₁ : 0 < y n i := (mul_pos h.rate_pos hn₁).trans_le (hr i hu (hx.trans ht.2))
      simp only [hx,and_true,ite_true,Real.sq_sqrt hn₁.le]
      field_simp
    | false =>
      have e₁ := dirac_moment_eq_zero one_ne_zero
      simp only [pow_one] at e₁
      simp only
          [h.censored n i hu,Bool.false_eq_true,false_and,ite_false,hx,ite_true,
            dirac_moment_eq_zero
              two_ne_zero,e₁,sub_self,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  · simp only [hx,and_false,ite_false]

omit [∀ n i, IsProbabilityMeasure (P n i)] in
theorem Rates.tendsto_fourth (h : Rates P x u y a b r D α U) (hab : a ≤ b) :
    Tendsto (fun n => fourth P x (fun n => √(n : ℝ)) n b) atTop (𝓝 0) := by
  have h₁ := h.sums b ⟨hab,le_rfl⟩
  have h₂ : Tendsto (fun n : ℕ => (24+D)/r^2*(n : ℝ)⁻¹*∑ i, if u n i = true ∧ x n i ≤ b then (n : ℝ)/y n i^2 else 0) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul ((24+D)/r^2)).mul h₁
  have hv := h.tendsto_vanish.eventually (ge_mem_nhds zero_lt_one)
  refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun i _ => ?_) ?_ h₂
  · split_ifs
    · exact mul_nonneg (by positivity) (integral_nonneg fun s => pow_nonneg (clip_nonneg s) 4)
    · exact le_rfl
  filter_upwards [h.moments,h.risk,hv,eventually_gt_atTop 0] with n hn hr hv hn₀
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  have r₁ : 0 < r*n := mul_pos h.rate_pos hn₁
  have hD := h.bound_nonneg
  rw [fourth,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : x n i ≤ b
  · cases hu : u n i with
    | true =>
      have y₁ := hr i hu hx
      have y₀ := r₁.trans_le y₁
      have y₂ : y n i^(-α) ≤ 1 := (Real.rpow_le_rpow_of_nonpos r₁ y₁ (neg_nonpos.mpr h.exponent_pos.le)).trans hv
      have e₁ := (abs_le.mp (hn i hu hx 4 (by decide))).2
      have e₂ : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [e₂] at e₁
      have e₃ : y n i^4*∫ s, clip s^4 ∂P n i ≤ 24+D := by nlinarith [mul_le_mul_of_nonneg_left y₂ hD]
      simp only [hx,and_true,ite_true]
      have e₄ : √(n : ℝ)^4 = (n : ℝ)^2 := by rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt hn₁.le]
      rw [e₄]
      generalize ∫ s, clip s^4 ∂P n i = q at *
      have e₅ : q ≤ (24+D)/y n i^4 := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have e₆ : (r*n)^2 ≤ y n i^2 := pow_le_pow_left₀ r₁.le y₁ 2
      calc (n : ℝ)^2*q ≤ (n : ℝ)^2*((24+D)/y n i^4) := by gcongr
        _ = (24+D)*((n : ℝ)/y n i^2)*((n : ℝ)/y n i^2) := by field_simp
        _ ≤ (24+D)*((n : ℝ)/(r*n)^2)*((n : ℝ)/y n i^2) := by gcongr
        _ = _ := by field_simp
    | false => simp only
                 [h.censored n i hu,Bool.false_eq_true,false_and,ite_false,hx,ite_true,
                   dirac_moment_eq_zero four_ne_zero,mul_zero,le_refl]
  · simp only [hx,and_false,ite_false,mul_zero,le_refl]

omit [∀ n i, IsProbabilityMeasure (P n i)] in
/-- The sum of the means of the jumps differs from the sum of 1/y by a term of order n^(-α), uniformly in time. -/
theorem Rates.exists_mean_close (h : Rates P x u y a b r D α U) (hab : a ≤ b)
    (hy : ∀ᶠ n : ℕ in atTop, ∀ i, y n i ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ t ≤ b, |(∑ i, if x n i ≤ t then ∫ s, clip s ∂P n i else 0)-∑ i, if u n i = true ∧ x n i ≤ t then (y n i)⁻¹ else 0| ≤ C*(n : ℝ)^(-α) := by
  have hD := h.bound_nonneg
  have h₁ := (h.sums b ⟨hab,le_rfl⟩).eventually (gt_mem_nhds (lt_add_one (U b)))
  refine ⟨D*r^(-α)*|U b+1|,by have := h.rate_pos; positivity,?_⟩
  filter_upwards [h.moments,h.risk,h₁,hy,eventually_gt_atTop 0] with n hn hr h₁ hy hn₀ t ht
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  have r₁ : 0 < r*n := mul_pos h.rate_pos hn₁
  rw [← Finset.sum_sub_distrib]
  have h₂ : ∀ i ∈ Finset.univ, |(if x n i ≤ t then ∫ s, clip s ∂P n i else 0)-if u n i = true ∧ x n i ≤ t then (y n i)⁻¹ else 0| ≤ D*(r*n)^(-α)*if u n i = true ∧ x n i ≤ b then (n : ℝ)/y n i^2 else 0 := fun i _ => by
    by_cases hx : x n i ≤ t
    · have hb := hx.trans ht
      cases hu : u n i with
      | true =>
        have y₁ := hr i hu hb
        have y₀ := r₁.trans_le y₁
        have y₂ : y n i^(-α) ≤ (r*n)^(-α) := Real.rpow_le_rpow_of_nonpos r₁ y₁ (neg_nonpos.mpr h.exponent_pos.le)
        have e₁ := hn i hu hb 1 (by decide)
        simp only [pow_one,Nat.factorial_one,Nat.cast_one] at e₁
        simp only [hx,hb,and_true,ite_true]
        generalize ∫ s, clip s ∂P n i = q at *
        have e₂ : q-(y n i)⁻¹ = (y n i)⁻¹*(y n i*q-1) := by field_simp
        have e₃ : (y n i)⁻¹ ≤ (n : ℝ)/y n i^2 := by
          rw [inv_eq_one_div,div_le_div_iff₀ y₀ (by positivity)]
          nlinarith [hy i]
        rw [e₂,abs_mul,abs_of_pos (inv_pos.mpr y₀),mul_comm]
        exact mul_le_mul (e₁.trans (mul_le_mul_of_nonneg_left y₂ hD)) e₃ (inv_pos.mpr y₀).le (by positivity)
      | false =>
        have e₁ := dirac_moment_eq_zero one_ne_zero
        simp only [pow_one] at e₁
        simp only [h.censored n i hu,e₁,Bool.false_eq_true,false_and,ite_false,ite_self,sub_self,abs_zero,mul_zero,le_refl]
    · simp only [hx,and_false,ite_false,sub_self,abs_zero]
      refine mul_nonneg (by positivity) ?_
      split_ifs <;> positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h₂).trans ?_)
  rw [← Finset.mul_sum,Real.mul_rpow h.rate_pos.le hn₁.le]
  calc _ ≤ D*(r^(-α)*(n : ℝ)^(-α))*|U b+1| := mul_le_mul_of_nonneg_left (h₁.le.trans (le_abs_self _)) (by have := h.rate_pos; positivity)
    _ = _ := by ring

/-- The centered sum of the jumps converges weakly to a Gaussian process with independent increments and the variance function U. -/
theorem Rates.exists_limit (h : Rates P x u y a b r D α U) (hab : a ≤ b)
    (hU : ContinuousOn U (Icc a b)) :
    ∃ ν : Measure (LInf (Icc a b)), IsProbabilityMeasure ν ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ ν K) ∧
      (∀ k (s : Fin k → Icc a b), ν.map (coordVec s) = multivariateGaussian 0 (Matrix.of fun j l => U (min (s j : ℝ) (s l)))) ∧
      WeakConv (fun n => Measure.pi (P n)) (process P x (fun n => √(n : ℝ)) a b) atTop ν ∧
      ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s-z t| ≤ ε :=
  exists_jump P x _ hab (fun _ => Real.sqrt_nonneg _) (hU.const_mul 2)
      (fun _ ht => h.tendsto_energy ht) (fun _ ht => h.tendsto_spread ht) (h.tendsto_fourth hab)

end NonparametricBayes.JumpAsymptotics
end
