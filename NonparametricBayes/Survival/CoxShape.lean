/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.CoxRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Conditions for the Bernstein–von Mises theorem for the regression coefficient, for a fixed data sequence
GV (2017), Theorem 13.36, p. 427. The likelihood ratios satisfy the conditions of the general theorem on local limits of posterior laws. Outside a large ball, the logarithm of the partial likelihood decreases linearly, and the other factors grow at most like a power of the distance.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Metric Module
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.CoxShape
open HazardMoments hiding moment
open CoxFactors CoxNorming CoxTails CoxBounds CoxLipschitz PartialLikelihood CoxDensity CoxRatio LocalPosterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem prod_fails_eq_exp_logPartial {n : ℕ} (d : Fin n → ℝ × Bool) (Z : Fin n → E) (β : E) :
    ∏ i ∈ fails d, rel Z β i/total d Z β (d i).1 = Real.exp (logPartial d Z β) := by
  rw [logPartial,Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_sub,Real.exp_log (total_pos d Z β i),rel]

theorem eventually_log_growth_le {c Q : ℝ} (hc : 0 < c) (hQ : 0 < Q) : ∀ᶠ x : ℝ in atTop,
    Real.log (Q*x) ≤ c*x := by
  have h₁ := Real.isLittleO_log_id_atTop.bound (half_pos hc)
  have h₂ : Tendsto (fun x : ℝ => c/2*x) atTop atTop := tendsto_id.const_mul_atTop (half_pos hc)
  filter_upwards [h₁,h₂.eventually_ge_atTop (Real.log Q),eventually_gt_atTop 0] with x h₁ h₂ hx
  rw [id,Real.norm_eq_abs,Real.norm_of_nonneg hx.le] at h₁
  rw [Real.log_mul hQ.ne' hx.ne']
  linarith [le_abs_self (Real.log x)]

variable {α : Measure ℝ} {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {a b l A B C γ κ r K : ℝ}

/-- An upper bound for the density, for all regression coefficients. -/
theorem density_le {n : ℕ} {d : Fin n → ℝ × Bool} {Z : Fin n → E}
    (hI : Intensity α q q₀ a b l A B C γ κ) (hd : ∀ i, (d i).1 ∈ Icc a b) (hZ : ∀ i, ‖Z i‖ ≤ K)
      (hK : 0 ≤ K) (β : E) :
    density α q b d Z β ≤ ((12*(A+C*2^κ)+2*B)*(1+K*‖β‖))^(fails d).card*Real.exp (logPartial d Z β) := by
  rw [← prod_fails_eq_exp_logPartial,← Finset.prod_const,← Finset.prod_mul_distrib,
      CoxDensity.density]
  have h₁ : Real.exp (-poisson α q b d Z β) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hI.poisson_nonneg β))
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => norming_nonneg (hI.nonneg _) (rel_pos Z β i).le _) h₁).trans ?_
  refine Finset.prod_le_prod₀ (fun i _ => norming_nonneg (hI.nonneg _) (rel_pos Z β i).le _) fun i _ => ?_
  have h₂ :=
      norming_le (m := 1+K*‖β‖) (hI.near _ (hd i)) (hI.nonneg _) (hI.center_le (hd i))
        hI.constant_nonneg hI.exponent_pos hI.singular_nonneg (hI.integrable _ (hd i))
          (hI.integral_le _ (hd i)) (rel_pos Z β i) (rel_le_total d Z β i)
    (by linarith [mul_nonneg hK (norm_nonneg β)])
      ((rel_mem_Icc_exp_neg hZ β i).2.trans (Real.exp_le_exp.mpr (by linarith)))
  rwa [← mul_assoc] at h₂

/-- A lower bound for the density. -/
theorem exp_neg_poisson_le_density {n : ℕ} {d : Fin n → ℝ × Bool} {Z : Fin n → E} {β : E}
    (hl : 0 < l)
      (h : ∀ i, l/4*(rel Z β i/total d Z β (d i).1) ≤
        norming (q (d i).1) (rel Z β i) (total d Z β (d i).1)) :
    Real.exp (-poisson α q b d Z β)*((l/4)^(fails d).card*Real.exp (logPartial d Z β)) ≤ density α q b d Z β := by
  rw [← prod_fails_eq_exp_logPartial,← Finset.prod_const,← Finset.prod_mul_distrib,
      CoxDensity.density]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => h i) (Real.exp_pos _).le
  have := div_pos (rel_pos Z β i) (total_pos d Z β i)
  positivity

variable [MeasurableSpace E] [BorelSpace E] {d : ∀ n, Fin n → ℝ × Bool} {Z : ∀ n, Fin n → E} {β₀ : E} {m : ℕ → E} {J : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Poisson factor at the maximizer is negligible. -/
theorem eventually_poisson_le (h : Regular d Z β₀ m J a b r K)
    (hI : Intensity α q q₀ a b l A B C γ κ) {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop,
      poisson α q b (d n) (Z n) (m n) ≤ c*n := by
  have hK := h.bound_nonneg
  have hA := hI.upper_nonneg
  have hB := hI.integral_nonneg
  have hC := hI.constant_nonneg
  have hcenter : ∀ᶠ n in atTop, ‖m n‖ < ‖β₀‖+1 := h.center.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨M,hM⟩ : ∃ M, M = K*(‖β₀‖+1) := ⟨_,rfl⟩
  obtain ⟨D,hD⟩ : ∃ D, D = (4*(A+C*2^κ)+2*B)*√(Real.exp M)*(α (Iic b)).toReal := ⟨_,rfl⟩
  have t₁ : Tendsto (fun n : ℕ => c*√(n : ℝ)) atTop atTop := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have t₂ : Tendsto (fun n : ℕ => r*Real.exp (-M)*(n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos h.rate_pos (Real.exp_pos _))
  filter_upwards [hcenter,h.risk,t₁.eventually_ge_atTop D,t₂.eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄
  have k₁ : K*‖m n‖ ≤ M := by rw [hM]; exact mul_le_mul_of_nonneg_left h₁.le hK
  have k₂ : 1 ≤ ((risk (d n) b).card : ℝ)*Real.exp (-(K*‖m n‖)) := by
    have := mul_le_mul h₂ (Real.exp_le_exp.mpr (neg_le_neg k₁)) (Real.exp_pos _).le (Nat.cast_nonneg _)
    linarith
  refine (hI.poisson_le (h.bounded n) (m n) k₂).2.trans ?_
  have k₃ : √(n*Real.exp (K*‖m n‖)) ≤ √n*√(Real.exp M) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr k₁) (Nat.cast_nonneg n))
  have k₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k₃ (show 0 ≤ 4*(A+C*2^κ)+2*B by positivity)) (ENNReal.toReal_nonneg (a := α (Iic b)))
  have k₅ := mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg (n : ℝ))
  rw [mul_assoc c,Real.mul_self_sqrt (Nat.cast_nonneg n),hD] at k₅
  linarith

/-- The likelihood ratio is exponentially small outside a large ball. -/
theorem exists_outside [FiniteDimensional ℝ E] (h : Regular d Z β₀ m J a b r K)
    (hI : Intensity α q q₀ a b l A B C γ κ) :
    ∃ M c : ℝ, 1 ≤ M ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ v, M < ‖v‖ → likelihoodRatio α q b d Z m n (m n+v) ≤ Real.exp (-c*√(n : ℝ)^2) := by
  obtain ⟨c',hc',hexp⟩ := h.exists_expansion
  obtain ⟨c,hc₁⟩ : ∃ c, c = c'*Real.exp (-(2*K)) := ⟨_,rfl⟩
  have hc : 0 < c := by rw [hc₁]; positivity
  have hK := h.bound_nonneg
  have hA := hI.upper_nonneg
  have hB := hI.integral_nonneg
  have hC := hI.constant_nonneg
  have hl := hI.lower_pos
  obtain ⟨P,hP⟩ : ∃ P, P = 12*(A+C*2^κ)+2*B := ⟨_,rfl⟩
  have hP₀ : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨Q,hQ⟩ : ∃ Q, Q = (1+4*P/l)*(1+K*(‖β₀‖+1+1)) := ⟨_,rfl⟩
  have hQ₀ : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  obtain ⟨M,hM⟩ :=
      eventually_atTop.mp
        (eventually_log_growth_le (c := c/2) (by positivity) (zero_lt_one.trans_le hQ₀))
  obtain ⟨D,N,hD,hcomp⟩ := hI.exists_compact (E := E) hK h.rate_pos (M := ‖β₀‖+1) (by positivity)
  have hcenter : ∀ᶠ n in atTop, ‖m n‖ < ‖β₀‖+1 := h.center.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨max 1 M,c/4,le_max_left _ _,by positivity,?_⟩
  filter_upwards
      [h.risk,hcenter,tendsto_natCast_atTop_atTop.eventually_ge_atTop N,hexp,
        eventually_poisson_le h hI (c := c/4) (by positivity)] with n hr hcn hN he hp v hv
  have hv₁ : 1 ≤ ‖v‖ := (le_max_left _ _).trans hv.le
  have hv₂ : M ≤ ‖v‖ := (le_max_right _ _).trans hv.le
  have g₁ := (hcomp n (d n) (Z n) hN (h.times n) (h.bounded n) hr).1 (m n) hcn.le
  have low := exp_neg_poisson_le_density (α := α) (b := b) hl g₁
  have up := density_le hI (h.times n) (h.bounded n) hK (m n+v)
  rw [← hP] at up
  obtain ⟨k,hk⟩ : ∃ k, k = (fails (d n)).card := ⟨_,rfl⟩
  have hkn : k ≤ n := by rw [hk]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [← hk] at low up
  have hpos : 0 < Real.exp (-poisson α q b (d n) (Z n) (m n))*((l/4)^k*Real.exp (logPartial (d n) (Z n) (m n))) := by positivity
  have h₁ : (4*P/l*(1+K*‖m n+v‖))^k ≤ (Q*‖v‖)^n := by
    have b₁ : ‖m n+v‖ ≤ (‖β₀‖+1+1)*‖v‖ := by
      have := norm_add_le (m n) v
      nlinarith [norm_nonneg β₀]
    have b₂ : 1+K*‖m n+v‖ ≤ (1+K*(‖β₀‖+1+1))*‖v‖ := by
      have := mul_le_mul_of_nonneg_left b₁ hK
      linarith
    have b₃ : 4*P/l*(1+K*‖m n+v‖) ≤ Q*‖v‖ := by
      rw [hQ,mul_assoc]
      exact mul_le_mul (by linarith) b₂ (by positivity) (by positivity)
    exact (pow_le_pow_left₀ (by positivity) b₃ k).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hQ₀ hv₁) hkn)
  have h₂ : (Q*‖v‖)^n ≤ Real.exp (n*(c/2*‖v‖)) := by
    have b₁ : 0 < Q*‖v‖ := by positivity
    rw [← Real.exp_log (pow_pos b₁ n),Real.log_pow]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM _ hv₂) (Nat.cast_nonneg n))
  have h₃ := he.2 v hv₁
  rw [← hc₁] at h₃
  have hd₀ : 0 < density α q b (d n) (Z n) (m n) := hpos.trans_le low
  rw [likelihoodRatio,div_le_iff₀ hd₀]
  refine up.trans (le_trans ?_ (mul_le_mul_of_nonneg_left low (Real.exp_pos _).le))
  have e₁ : (P*(1+K*‖m n+v‖))^k = (4*P/l*(1+K*‖m n+v‖))^k*(l/4)^k := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [e₁,mul_right_comm,show Real.exp (-(c/4)*√(n : ℝ)^2)*(Real.exp (-poisson α q b (d n) (Z n) (m n))*((l/4)^k*Real.exp (logPartial (d n) (Z n) (m n)))) = Real.exp (-(c/4)*√(n : ℝ)^2)*Real.exp (-poisson α q b (d n) (Z n) (m n))*Real.exp (logPartial (d n) (Z n) (m n))*(l/4)^k by ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (h₁.trans h₂) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Real.sq_sqrt (Nat.cast_nonneg n)]
  have h₄ : c*n ≤ c*n*‖v‖ := le_mul_of_one_le_right (by positivity) hv₁
  linarith

/-- The posterior laws of the regression coefficient satisfy the conditions of the general theorem. -/
theorem shape [FiniteDimensional ℝ E] [SFinite α] (h : Regular d Z β₀ m J a b r K) (hI : Intensity α q q₀ a b l A B C γ κ) (hγ : 1/2 < γ)
    {Pi : Measure E} {p : E → ℝ≥0} {ε₀ : ℝ} (hε : 0 < ε₀) (hp : Pi.restrict (ball β₀ ε₀) = (volume.restrict (ball β₀ ε₀)).withDensity fun β => (p β : ℝ≥0∞)) (hpm : Measurable p) (hpc : ContinuousAt p β₀) (hp₀ : 0 < p β₀) :
    ∃ M c C' : ℝ, ∃ δ : ℕ → ℝ, Shape Pi β₀ p ε₀ M c C' (fun n => √(n : ℝ)) δ m (likelihoodRatio α q b d Z m) fun v => Real.exp (-(J v/2)) := by
  obtain ⟨M,c₁,hM,hc₁,hout⟩ := exists_outside h hI
  obtain ⟨c',hc',hexp⟩ := h.exists_expansion
  obtain ⟨D,hD,hcomp⟩ := h.exists_compare hI (M := M) (by linarith)
  obtain ⟨c,hc₂⟩ : ∃ c, c = c'*Real.exp (-(2*(K*M))) := ⟨_,rfl⟩
  have hc : 0 < c := by rw [hc₂]; positivity
  have hroot : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨M,c/2,Real.exp (D^2/(2*c)),fun n => Real.exp (-c₁*√(n : ℝ)^2),
      ⟨hε,hp,hpm,hpc,hp₀,hroot,h.center,
        fun n β => div_nonneg (density_nonneg hI.nonneg β) (density_nonneg hI.nonneg _),fun n =>
          (measurable_density α hI.measurable b (d n) (Z n)).div_const _,h.tendsto_likelihoodRatio
            hI hγ,by linarith,by positivity,?_,hout,tendsto_power_decay _ hc₁ hroot⟩⟩
  filter_upwards [hcomp,hexp,eventually_ge_atTop 1] with n h₁ h₂ hn v hv
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨g₁,g₂⟩ := h₁.2 v hv
  have g₃ := h₂.1 M v hv
  rw [← hc₂] at g₃
  have g₄ : (n : ℝ)^(1-γ) ≤ √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have g₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g₄ (norm_nonneg v)) hD
  rw [← Real.exp_log g₁,← Real.exp_add,Real.exp_le_exp]
  have g₆ := (abs_le.mp g₂).2
  have g₇ : (√(n : ℝ)*‖v‖)^2 = n*‖v‖^2 := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  have g₈ : D*(√(n : ℝ)*‖v‖) ≤ D^2/(2*c)+c/2*(√(n : ℝ)*‖v‖)^2 := by
    have := sq_nonneg (D/c-√(n : ℝ)*‖v‖)
    have e : D^2/(2*c)+c/2*(√(n : ℝ)*‖v‖)^2-D*(√(n : ℝ)*‖v‖) = c/2*(D/c-√(n : ℝ)*‖v‖)^2 := by field_simp; ring
    nlinarith
  rw [g₇] at g₈ ⊢
  linarith

end NonparametricBayes.CoxShape
end
