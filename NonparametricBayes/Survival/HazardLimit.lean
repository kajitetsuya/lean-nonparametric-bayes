/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.JumpAsymptotics
import NonparametricBayes.Survival.ProcessLimit
import NonparametricBayes.Survival.SmoothPrior

/-! # The Bernstein–von Mises theorem for the cumulative hazard function, for a fixed data sequence
GV (2017), Theorem 13.23, p. 417. The prior has the intensity s⁻¹q(x,s) α(dx) ds. The data satisfy the conditions that hold almost surely for independent observations with a continuous law of the survival times: the failure times are distinct, the number at risk is at least of order n up to the end of the interval, and the sums of n/Y² over the failures converge.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.HazardLimit
open HazardMoments hiding moment
open EmpiricalProcess.CubeRoot JumpProcess JumpAsymptotics HazardPaths JumpMoments SmoothPrior KnownJumps ProcessLaw CensoredData SurvivalConjugacy HazardMarks HazardProcess ProcessLimit CoxFormulas

/-- The conditions on the prior. The bounds on q and q₀ hold on the interval [a,b]. The function q is measurable and nonnegative, the mean of the cumulative hazard function is finite at every time, and there are no points before time a. -/
structure SmoothConditions (α : Measure ℝ) (q : ℝ → ℝ → ℝ) (q₀ : ℝ → ℝ) (a b l A C β κ : ℝ) : Prop where
  measurable : Measurable (Function.uncurry q)
  nonneg : ∀ x, ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ q x s
  start : α (Iio a) = 0
  finite : ∀ t, cumulative (α ⊗ₘ sizeKernel q) t ≠ ⊤
  mass : α (Iic b) ≠ ⊤
  lower_pos : 0 < l
  lower : ∀ x ∈ Icc a b, l ≤ q₀ x
  upper : ∀ x ∈ Icc a b, q₀ x ≤ A
  constant_nonneg : 0 ≤ C
  exponent_pos : 0 < β
  exponent_le : β ≤ 1
  singular_nonneg : 0 ≤ κ
  near : ∀ x ∈ Icc a b, Near (q x) (q₀ x) C β κ

/-- The conditions on the data. -/
structure Typical (d : ∀ n, Fin n → ℝ × Bool) (a b r : ℝ) (U : ℝ → ℝ) : Prop where
  rate_pos : 0 < r
  start : ∀ n i, a ≤ (d n i).1
  distinct : ∀ n i j, (d n i).2 = true → (d n j).2 = true → (d n i).1 = (d n j).1 → i = j
  risk : ∀ᶠ n : ℕ in atTop, r*n ≤ atRisk (d n) b
  sums : ∀ t ∈ Icc a b, Tendsto (fun n : ℕ => ∑ i, if (d n i).2 = true ∧ (d n i).1 ≤ t then (n : ℝ)/(atRisk (d n) (d n i).1 : ℝ)^2 else 0) atTop (𝓝 (U t))

/-- The Nelson–Aalen estimator for data with distinct failure times. -/
def nelsonAalen {n : ℕ} (d : Fin n → ℝ × Bool) (t : ℝ) : ℝ := ∑ i, if (d i).2 = true ∧ (d i).1 ≤ t then (atRisk d (d i).1 : ℝ)⁻¹ else 0

/-- The prior has no fixed jump times. -/
def noTimes (e : Empty) : ℝ := e.elim

/-- The prior has no fixed jump times. -/
def noLaws (e : Empty) : Measure ℝ := e.elim

instance (e : Empty) : IsProbabilityMeasure (noLaws e) := e.elim

variable {n : ℕ}

/-- The fixed times of the posterior. -/
abbrev Failures (d : Fin n → ℝ × Bool) : Type := Empty ⊕ New noTimes d

instance (d : Fin n → ℝ × Bool) : Fintype (Failures d) := Fintype.ofFinite _

/-- The updated law of the points of the cumulative hazard function. If α has no atoms, it is a version of the posterior law under the conditions of `HazardTheorem.isPosterior`. -/
def posteriorLaw (α : Measure ℝ) [SigmaFinite α] (q : ℝ → ℝ → ℝ) (d : Fin n → ℝ × Bool) : Measure (Measure (ℝ × ℝ)) :=
  processLaw (newTimes noTimes d) (posteriorJumps noTimes noLaws (sizeKernel q) 0 d) (updated α q d)

instance (α : Measure ℝ) [SigmaFinite α] (q : ℝ → ℝ → ℝ) (d : Fin n → ℝ × Bool) :
    IsProbabilityMeasure (posteriorLaw α q d) := isProbabilityMeasure_processLaw _ _ _

theorem fresh_iff {d : Fin n → ℝ × Bool} (h : ∀ i j, (d i).2 = true → (d j).2 = true → (d i).1 = (d j).1 → i = j) (i : Fin n) : Fresh noTimes d i ↔ (d i).2 = true :=
  ⟨fun h' => h'.1,fun h' => ⟨h',fun e => e.elim,fun j hj hj' => hj.ne (h j i hj'.1 h' hj'.2)⟩⟩

theorem deaths_one {d : Fin n → ℝ × Bool} (h : ∀ i j, (d i).2 = true → (d j).2 = true → (d i).1 = (d j).1 → i = j) {i : Fin n} (hi : (d i).2 = true) : deaths d (d i).1 = 1 := by
  classical
  rw [deaths,Finset.card_eq_one]
  refine ⟨i,Finset.ext fun j => ?_⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact ⟨fun hj => h j i hj.1 hi hj.2,fun hj => by rw [hj]; exact ⟨hi,rfl⟩⟩

/-- Sums over the fixed times of the posterior are sums over the failures. -/
theorem sum_failures {d : Fin n → ℝ × Bool} (h : ∀ i j, (d i).2 = true → (d j).2 = true → (d i).1 = (d j).1 → i = j) (g : ℝ → ℝ) (t : ℝ) :
    ∑ k : Failures d, (if newTimes noTimes d k ≤ t then g (newTimes noTimes d k) else 0) = ∑ i, if (d i).2 = true ∧ (d i).1 ≤ t then g (d i).1 else 0 := by
  classical
  have h₁ : ∑ k : Failures d, (if newTimes noTimes d k ≤ t then g (newTimes noTimes d k) else 0) = ∑ i : New noTimes d, if (d i).1 ≤ t then g (d i).1 else 0 :=
    (Fintype.sum_equiv (Equiv.emptySum Empty (New noTimes d)) _ _ fun k => by
      cases k with
      | inl e => exact e.elim
      | inr i => rfl)
  rw [h₁,← Finset.sum_subtype (Finset.univ.filter fun i => (d i).2 = true) (fun i => by rw [Finset.mem_filter,fresh_iff h]; exact and_iff_right (Finset.mem_univ i)) (fun i => if (d i).1 ≤ t then g (d i).1 else 0),Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => (ite_and _ _ _ _).symm

theorem atRisk_antitone (d : Fin n → ℝ × Bool) : Antitone (atRisk d) := fun _ _ hst =>
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => hst.trans h)

theorem atRisk_le (d : Fin n → ℝ × Bool) (x : ℝ) : atRisk d x ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

variable {α : Measure ℝ} [SigmaFinite α] {q : ℝ → ℝ → ℝ} {q₀ : ℝ → ℝ} {a b l A C β κ r : ℝ} {U : ℝ → ℝ} {d : ∀ n, Fin n → ℝ × Bool}

theorem ae_posteriorJumps_unit_mem_Icc (hq : Measurable (Function.uncurry q)) (d : Fin n → ℝ × Bool)
    (k : Failures d) : ∀ᵐ s ∂posteriorJumps noTimes noLaws (sizeKernel q) 0 d k,
      s ∈ Icc (0 : ℝ) 1 := by
  cases k with
  | inl e => exact e.elim
  | inr i => exact ae_proportional_unit_mem_Icc (ae_sizeKernel_unit_mem_Icc hq _) _
               ⟨le_rfl,zero_le_one⟩

omit [SigmaFinite α] in
/-- The posterior jumps have the moments of exponential variables with mean 1/Y, up to a relative error of order Y^(-β). -/
theorem SmoothConditions.exists_eventually_abs_atRisk_le_atRisk_rpow
    (h : SmoothConditions α q q₀ a b l A C β κ) (hd : Typical d a b r U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ k : Failures (d n), newTimes noTimes (d n) k ≤ b → ∀ j ∈ ({1,2,4} : Finset ℕ),
      |(atRisk (d n) (newTimes noTimes (d n) k) : ℝ)^j*∫ s, clip s^j ∂posteriorJumps noTimes noLaws (sizeKernel q) 0 (d n) k-j.factorial| ≤ D*(atRisk (d n) (newTimes noTimes (d n) k) : ℝ)^(-β) := by
  have h₁ (j : ℕ) :=
      exists_moment_ratio (a := l) (C := C) (α := β) (κ := κ) h.lower_pos h.constant_nonneg
        h.exponent_pos h.exponent_le h.singular_nonneg j
  choose D Y hD hY hm using h₁
  refine ⟨D 1+D 2+D 4,add_nonneg (add_nonneg (hD 1) (hD 2)) (hD 4),?_⟩
  have h₂ : Tendsto (fun n : ℕ => r*(n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hd.rate_pos
  filter_upwards [hd.risk,h₂.eventually_ge_atTop (max (max (Y 1) (Y 2)) (max (Y 4) (κ+1)))] with n hn hn' k hk j hj
  cases k with
  | inl e => exact e.elim
  | inr i =>
    change (d n i).1 ≤ b at hk
    change |(atRisk (d n) (d n i).1 : ℝ)^j*∫ s, clip s^j ∂proportional (sizeKernel q (d n i).1) (jumpLikelihood (d n) (d n i).1) 0-j.factorial| ≤ (D 1+D 2+D 4)*(atRisk (d n) (d n i).1 : ℝ)^(-β)
    have hx : (d n i).1 ∈ Icc a b := ⟨hd.start n i,hk⟩
    have y₁ : r*n ≤ atRisk (d n) (d n i).1 := hn.trans (by exact_mod_cast atRisk_antitone (d n) hk)
    have y₂ := hn'.trans y₁
    rw [newJump_eq h.measurable 0 (d n) (deaths_one (hd.distinct n) i.2.1)]
    generalize atRisk (d n) (d n i).1 = y at *
    have t₁ : Y 1 ≤ y := ((le_max_left _ _).trans (le_max_left _ _)).trans y₂
    have t₂ : Y 2 ≤ y := ((le_max_right _ _).trans (le_max_left _ _)).trans y₂
    have t₄ : Y 4 ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans y₂
    have t₅ : κ+1 ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans y₂
    have hy : κ < (y : ℝ) := by linarith
    have hy' : 1 ≤ y := by exact_mod_cast (hY 1).trans t₁
    have hq' := h.nonneg (d n i).1
    have hN := h.near _ hx
    have hm₀ := (hm 1 y t₁ (q (d n i).1) (q₀ (d n i).1) (h.lower _ hx) hN).1
    have e₁ : ∫ s, clip s^j ∂jumpLaw (q (d n i).1) 0 y = HazardMoments.moment (q (d n i).1) j y/HazardMoments.moment (q (d n i).1) 0 y := by
      rw [← integral_jumpLaw_eq_moment hN h.exponent_pos h.singular_nonneg hq' 0 j hy hy' hm₀]
      exact integral_congr_ae
          ((ae_jump_unit_mem_Ioo hN h.exponent_pos h.singular_nonneg hq' 0 hy hy' hm₀).mono fun s hs
            => congrArg (fun z : ℝ => z^j) (clip_eq (Ioo_subset_Icc_self hs)))
    rw [e₁]
    have h₃ : Y j ≤ y ∧ D j ≤ D 1+D 2+D 4 := by
      have := hD 1
      have := hD 2
      have := hD 4
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨t₁,by linarith⟩
      · exact ⟨t₂,by linarith⟩
      · exact ⟨t₄,by linarith⟩
    exact (hm j y h₃.1 _ _ (h.lower _ hx) hN).2.trans (mul_le_mul_of_nonneg_right h₃.2 (Real.rpow_nonneg (Nat.cast_nonneg _) _))

omit [SigmaFinite α] in
/-- The conditions of the limit theorem for independent jumps hold. -/
theorem SmoothConditions.rates (h : SmoothConditions α q q₀ a b l A C β κ) (hd : Typical d a b r U) :
    ∃ D : ℝ, Rates (laws fun n => posteriorJumps noTimes noLaws (sizeKernel q) 0 (d n)) (times fun n => newTimes noTimes (d n)) (fun _ _ => true) (fun n i => (atRisk (d n) (times (fun n => newTimes noTimes (d n)) n i) : ℝ)) a b r D β U := by
  obtain ⟨D,hD,hm⟩ := h.exists_eventually_abs_atRisk_le_atRisk_rpow hd
  refine ⟨D,hd.rate_pos,hD,h.exponent_pos,fun _ _ hu => absurd hu (by decide),?_,?_,fun t ht => ?_⟩
  · filter_upwards [hd.risk] with n hn i _ hi
    exact hn.trans (by exact_mod_cast atRisk_antitone (d n) hi)
  · filter_upwards [hm] with n hn i _ hi j hj
    exact hn _ hi j hj
  · refine (hd.sums t ht).congr fun n => ?_
    simp only [true_and]
    rw [← sum_failures (hd.distinct n) (fun x => (n : ℝ)/(atRisk (d n) x : ℝ)^2) t]
    exact (Equiv.sum_comp (Fintype.equivFin (Failures (d n))).symm fun k => if newTimes noTimes (d n) k ≤ t then (n : ℝ)/(atRisk (d n) (newTimes noTimes (d n) k) : ℝ)^2 else 0).symm

/-- The mean of the Poisson part is of the order 1/n. -/
theorem SmoothConditions.exists_eventually_toReal_cumulative_le
    (h : SmoothConditions α q q₀ a b l A C β κ) (hab : a ≤ b) (hd : Typical d a b r U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, (cumulative (updated α q (d n)) b).toReal ≤ M/n := by
  have hA : 0 ≤ A := (h.lower_pos.le.trans (h.lower a ⟨le_rfl,hab⟩)).trans (h.upper a ⟨le_rfl,hab⟩)
  have hr := hd.rate_pos
  have hC := h.constant_nonneg
  refine ⟨2*(A+C)/r*(α (Iic b)).toReal,by positivity,?_⟩
  have h₂ : Tendsto (fun n : ℕ => r*(n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hr
  filter_upwards [hd.risk,h₂.eventually_ge_atTop (2*κ+1),eventually_gt_atTop 0] with n hn hn' hn₀
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hκ := h.singular_nonneg
  have h₃ : κ < r*n := by linarith
  have h₄ :=
      cumulative_le α h.measurable h.start hA h.near
        (fun x hx => abs_le.mpr ⟨by linarith [h.lower x hx,h.lower_pos],h.upper x hx⟩) hC
          h.exponent_pos hκ (d n) h₃ fun x hx => hn.trans
            (by exact_mod_cast atRisk_antitone (d n) hx)
  have h₅ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.mass) h₄
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_nonneg (add_nonneg hA hC) (sub_pos.mpr h₃).le)] at h₅
  refine h₅.trans ?_
  have h₆ : (A+C)/(r*n-κ) ≤ 2*(A+C)/(r*n) := by
    rw [div_le_div_iff₀ (sub_pos.mpr h₃) (mul_pos hr hn₁)]
    nlinarith [add_nonneg hA hC]
  calc _ ≤ 2*(A+C)/(r*n)*(α (Iic b)).toReal := mul_le_mul_of_nonneg_right h₆ ENNReal.toReal_nonneg
    _ = _ := by field_simp

/-- The posterior mean of the cumulative hazard function. -/
def posteriorMean (α : Measure ℝ) [SigmaFinite α] (q : ℝ → ℝ → ℝ) (d : Fin n → ℝ × Bool) (t : ℝ) : ℝ := ∫ N, (cumulative N t).toReal ∂posteriorLaw α q d

/-- The posterior process, centered at the posterior mean. -/
def centered (α : Measure ℝ) [SigmaFinite α] (q : ℝ → ℝ → ℝ) (a b : ℝ) (d : Fin n → ℝ × Bool) (N : Measure (ℝ × ℝ)) : LInf (Icc a b) := toLInf fun t : Icc a b => √(n : ℝ)*((cumulative N t).toReal-posteriorMean α q d t)

/-- The posterior process, centered at the Nelson–Aalen estimator. -/
def centeredEstimator (a b : ℝ) (d : Fin n → ℝ × Bool) (N : Measure (ℝ × ℝ)) : LInf (Icc a b) := toLInf fun t : Icc a b => √(n : ℝ)*((cumulative N t).toReal-nelsonAalen d t)

/-- The law of a Brownian motion with the time change U: a tight Gaussian law with the covariance U(min(s,t)) and with continuous paths. The function U is nonnegative and nondecreasing in the applications. -/
structure IsLimit (U : ℝ → ℝ) (a b : ℝ) (L : Measure (LInf (Icc a b))) : Prop where
  probability : IsProbabilityMeasure L
  tight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b)), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ L K
  marginals : ∀ k (s : Fin k → Icc a b), L.map (coordVec s) = multivariateGaussian 0 (Matrix.of fun i j => U (min (s i : ℝ) (s j)))
  paths : ∀ᵐ z ∂L, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t, dist s t < δ → |z s-z t| ≤ ε

theorem IsLimit.unique {L L' : Measure (LInf (Icc a b))} (h : IsLimit U a b L) (h' : IsLimit U a b L') : L = L' := by
  have := h.probability
  have := h'.probability
  exact measure_eq_of_map_coordVec_eq_of_isTight h.tight h'.tight fun k s => (h.marginals k s).trans (h'.marginals k s).symm

/-- GV (2017), Theorem 13.23 (i), p. 417, for a fixed data sequence. -/
theorem SmoothConditions.centered_limit (h : SmoothConditions α q q₀ a b l A C β κ) (hab : a ≤ b) (hd : Typical d a b r U) (hU : ContinuousOn U (Icc a b)) :
    ∃ L : Measure (LInf (Icc a b)), IsLimit U a b L ∧ WeakConv (fun n => posteriorLaw α q (d n)) (fun n => centered α q a b (d n)) atTop L := by
  obtain ⟨D,hR⟩ := h.rates hd
  obtain ⟨L,hL,hK,hm,hw,hp⟩ := hR.exists_limit hab hU
  refine ⟨L,⟨hL,hK,hm,hp⟩,?_⟩
  obtain ⟨M,hM,hM'⟩ := h.exists_eventually_toReal_cumulative_le hab hd
  have h₁ : Tendsto (fun n : ℕ => √(n : ℝ)*(cumulative (updated α q (d n)) b).toReal) atTop (𝓝 0) := by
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
      (fun n => posteriorJumps noTimes noLaws (sizeKernel q) 0 (d n)) (fun n => updated α q (d n))
        (fun n => √(n : ℝ)) (fun _ => Real.sqrt_nonneg _)
          (fun n => ae_posteriorJumps_unit_mem_Icc h.measurable (d n))
    (fun n => ((updated_le α h.measurable (d n) b).trans_lt (h.finite b).lt_top).ne) h₁ hw

/-- GV (2017), Theorem 13.23 (ii), p. 417, for a fixed data sequence: the posterior mean differs from the Nelson–Aalen estimator by a term of order n^(-β), uniformly in time. -/
theorem SmoothConditions.exists_eventually_abs_posteriorMean_le_rpow
    (h : SmoothConditions α q q₀ a b l A C β κ) (hab : a ≤ b) (hd : Typical d a b r U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc a b, |posteriorMean α q (d n) t-nelsonAalen (d n) t| ≤ M*(n : ℝ)^(-β) := by
  obtain ⟨D,hR⟩ := h.rates hd
  obtain ⟨M₁,hM₁,h₁⟩ :=
      hR.exists_mean_close hab (Eventually.of_forall fun n i => by exact_mod_cast atRisk_le (d n) _)
  obtain ⟨M,hM,h₂⟩ := h.exists_eventually_toReal_cumulative_le hab hd
  refine ⟨M₁+M,add_nonneg hM₁ hM,?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop 1] with n h₁ h₂ hn t ht
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hν : cumulative (updated α q (d n)) t ≤ cumulative (updated α q (d n)) b := cumulative_mono _ ht.2
  have hf : cumulative (updated α q (d n)) b ≠ ⊤ := ((updated_le α h.measurable (d n) b).trans_lt (h.finite b).lt_top).ne
  have hB := ae_posteriorJumps_unit_mem_Icc h.measurable (d n)
  have e₁ : posteriorMean α q (d n) t = (∑ i, if times (fun n => newTimes noTimes (d n)) n i ≤ t then ∫ s, clip s ∂laws (fun n => posteriorJumps noTimes noLaws (sizeKernel q) 0 (d n)) n i else 0)+(cumulative (updated α q (d n)) t).toReal := by
    rw [posteriorMean,posteriorLaw,integral_processLaw_eq _ _ hB _ (hν.trans_lt hf.lt_top).ne]
    congr 1
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (Equiv.sum_comp (Fintype.equivFin (Failures (d n))).symm fun k => if newTimes noTimes (d n) k ≤ t then ∫ s, clip s ∂posteriorJumps noTimes noLaws (sizeKernel q) 0 (d n) k else 0).symm
    rw [integral_congr_ae ((hB k).mono fun s hs => (clip_eq hs).symm)]
  have e₂ : nelsonAalen (d n) t = ∑ i, if true = true ∧ times (fun n => newTimes noTimes (d n)) n i ≤ t then (atRisk (d n) (times (fun n => newTimes noTimes (d n)) n i) : ℝ)⁻¹ else 0 := by
    simp only [true_and]
    rw [nelsonAalen,← sum_failures (hd.distinct n) (fun x => (atRisk (d n) x : ℝ)⁻¹) t]
    exact (Equiv.sum_comp (Fintype.equivFin (Failures (d n))).symm fun k => if newTimes noTimes (d n) k ≤ t then (atRisk (d n) (newTimes noTimes (d n) k) : ℝ)⁻¹ else 0).symm
  have h₃ := h₁ t ht.2
  rw [← e₂] at h₃
  have h₄ : (cumulative (updated α q (d n)) t).toReal ≤ M*(n : ℝ)^(-β) := by
    refine ((ENNReal.toReal_mono hf hν).trans h₂).trans ?_
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg h.exponent_le)) hM
  have h₅ : 0 ≤ (cumulative (updated α q (d n)) t).toReal := ENNReal.toReal_nonneg
  rw [e₁]
  have h₆ := abs_le.mp h₃
  rw [abs_le]
  constructor <;> linarith [h₆.1,h₆.2]

/-- GV (2017), Theorem 13.23, last part, p. 417, for a fixed data sequence: for β > 1/2 the posterior mean can be replaced by the Nelson–Aalen estimator. -/
theorem SmoothConditions.weakConv_posteriorLaw (h : SmoothConditions α q q₀ a b l A C β κ)
    (hab : a ≤ b) (hd : Typical d a b r U) (hβ : 1/2 < β) {L : Measure (LInf (Icc a b))}
      [IsProbabilityMeasure L]
    (hL : WeakConv (fun n => posteriorLaw α q (d n)) (fun n => centered α q a b (d n)) atTop L) : WeakConv (fun n => posteriorLaw α q (d n)) (fun n => centeredEstimator a b (d n)) atTop L := by
  refine hL.of_distTendstoOuterProb fun ε hε => ?_
  obtain ⟨M,hM,h₁⟩ := h.exists_eventually_abs_posteriorMean_le_rpow hab hd
  have h₂ : Tendsto (fun n : ℕ => M*(n : ℝ)^(-(β-1/2))) atTop (𝓝 0) := by
    have h₃ : Tendsto (fun n : ℕ => (n : ℝ)^(-(β-1/2))) atTop (𝓝 0) := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h₃.const_mul M
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h₁,h₂.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n hn hn' hn₀
  have hn₁ : (0 : ℝ) < n := by exact_mod_cast hn₀
  have h₃ : ∀ᵐ N ∂posteriorLaw α q (d n), cumulative N b < ⊤ := by
    refine ae_lt_top (measurable_cumulative b) ?_
    rw [posteriorLaw,lintegral_cumulative]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun k _ => ?_,((updated_le α h.measurable (d n) b).trans_lt (h.finite b).lt_top).ne⟩
    split_ifs
    · refine ((lintegral_mono_ae
        ((ae_posteriorJumps_unit_mem_Icc h.measurable (d n) k).mono fun s hs =>
          ENNReal.ofReal_le_one.mpr hs.2)).trans_lt ?_).ne
      rw [lintegral_const,measure_univ,mul_one]
      exact ENNReal.one_lt_top
    · exact ENNReal.zero_ne_top
  refine (measure_mono_null (fun N hN => ?_) (ae_iff.mp h₃)).symm
  intro hf
  have hN' : ε < dist (centered α q a b (d n) N) (centeredEstimator a b (d n) N) := hN
  refine absurd hN' (not_lt.mpr ?_)
  have h₄ : BddAbove (range fun t : Icc a b => ‖√(n : ℝ)*((cumulative N t).toReal-nelsonAalen (d n) t)‖) := by
    refine ⟨√(n : ℝ)*((cumulative N b).toReal+∑ i, (atRisk (d n) (d n i).1 : ℝ)⁻¹),?_⟩
    rintro _ ⟨t,rfl⟩
    change ‖√(n : ℝ)*((cumulative N t).toReal-nelsonAalen (d n) t)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))) (Real.sqrt_nonneg _)
    · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hf.ne (cumulative_mono N t.2.2)
    · split_ifs
      · rw [Real.norm_of_nonneg (by positivity)]
      · rw [norm_zero]
        positivity
  refine PosteriorArray.toLInf_dist_le hε.le h₄ fun t => ?_
  rw [show √(n : ℝ)*((cumulative N t).toReal-posteriorMean α q (d n) t)-√(n : ℝ)*((cumulative N t).toReal-nelsonAalen (d n) t) = -(√(n : ℝ)*(posteriorMean α q (d n) t-nelsonAalen (d n) t)) by ring,abs_neg,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hn t t.2) (Real.sqrt_nonneg _)).trans (le_trans (le_of_eq ?_) hn'.le)
  rw [Real.sqrt_eq_rpow,mul_left_comm,← Real.rpow_add hn₁]
  congr 2
  ring

end NonparametricBayes.HazardLimit
end
