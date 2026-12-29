/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.PSeries
public import NonparametricBayes.SpeciesSampling.DistinctAverages

/-! # Growth of sums over the different observations of a discrete law
Used for Franssen and van der Vaart (2022), Corollary 2, PDF p. 6–7. For independent observations from a discrete law, the sum of a nonnegative function over the different values among the first `n` observations is of smaller order than `√n`, for almost every sequence, when the function times a power of the masses with exponent smaller than one half is summable.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.DistinctGrowth
open DistinctAverages

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The values seen among the first observations, weighted by a function. -/
def seenSum {J : Type*} (x : J → S) (g : J → ℝ≥0∞) (n : ℕ) (ω : ℕ → S) : ℝ≥0∞ := ∑' j, {ω : ℕ → S | ∃ i < n, ω i = x j}.indicator (fun _ => g j) ω

theorem measurableSet_seen (x : S) (n : ℕ) : MeasurableSet {ω : ℕ → S | ∃ i < n, ω i = x} := by
  have h : {ω : ℕ → S | ∃ i < n, ω i = x} = ⋃ i, ⋃ _ : i < n, (fun ω : ℕ → S => ω i) ⁻¹' {x} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (measurable_pi_apply i) (measurableSet_singleton x)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem seenSum_mono {J : Type*} (x : J → S) (g : J → ℝ≥0∞) (ω : ℕ → S) : Monotone fun n => seenSum x g n ω := fun m n h =>
  tsum_le_tsum fun j => indicator_le_indicator_of_subset (s := {ω : ℕ → S | ∃ i < m, ω i = x j}) (t := {ω : ℕ → S | ∃ i < n, ω i = x j}) (fun _ h₁ => h₁.imp fun _ h₂ => ⟨h₂.1.trans_le h,h₂.2⟩) (fun _ => zero_le) ω

theorem measure_infinitePi_le (P : Measure S) [IsProbabilityMeasure P] {θ : ℝ} (hθ : 0 ≤ θ)
    (h₁ : θ ≤ 1) (x : S) (n : ℕ) : Measure.infinitePi (fun _ : ℕ => P) {ω | ∃ i < n, ω i = x} ≤
      (n : ℝ≥0∞)^θ*(P {x})^θ := by
  have h₂ : Measure.infinitePi (fun _ : ℕ => P) {ω | ∃ i < n, ω i = x} ≤ n*P {x} := by
    have h : {ω : ℕ → S | ∃ i < n, ω i = x} = ⋃ i ∈ Finset.range n, (fun ω : ℕ → S => ω i) ⁻¹' {x} := by
      ext ω
      simp
    rw [h]
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun i _ => (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).measure_preimage (measurableSet_singleton x).nullMeasurableSet]
    simp
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hθ]
  rcases le_total (n*P {x}) 1 with h | h
  · refine h₂.trans ?_
    calc n*P {x} = (n*P {x})^(1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_ge h h₁
  · refine prob_le_one.trans ?_
    simpa using ENNReal.rpow_le_rpow h hθ

theorem lintegral_infinitePi_le {J : Type*} [Countable J] (P : Measure S) [IsProbabilityMeasure P]
    {θ : ℝ} (hθ : 0 ≤ θ) (h₁ : θ ≤ 1) (x : J → S) (g : J → ℝ≥0∞) (n : ℕ) :
    ∫⁻ ω, seenSum x g n ω ∂Measure.infinitePi (fun _ : ℕ => P) ≤ (n : ℝ≥0∞)^θ*∑' j, g j*(P {x j})^θ := by
  unfold seenSum
  rw [lintegral_tsum fun j => (measurable_const.indicator (measurableSet_seen (x j) n)).aemeasurable,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  rw [lintegral_indicator (measurableSet_seen (x j) n),lintegral_const,Measure.restrict_apply_univ]
  refine (mul_le_mul_right (measure_infinitePi_le P hθ h₁ (x j) n) _).trans (le_of_eq ?_)
  ring

theorem measurable_seenSum {J : Type*} [Countable J] (x : J → S) (g : J → ℝ≥0∞) (n : ℕ) : Measurable (seenSum x g n) :=
  Measurable.tsum fun j => measurable_const.indicator (measurableSet_seen (x j) n)

/-- The scaled sums over the values seen tend to zero along powers of two. -/
theorem ae_tendsto_seenSum_powers {J : Type*} [Countable J] (P : Measure S) [IsProbabilityMeasure P]
    {θ : ℝ} (hθ : 0 ≤ θ) (h₁ : θ < 1/2) (x : J → S) (g : J → ℝ≥0∞) (hg : ∑' j, g j*(P {x j})^θ ≠ ∞)
      :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), Tendsto (fun k : ℕ => ENNReal.ofReal ((√2)⁻¹^k)*seenSum x g (2^k) ω) atTop (𝓝 0) := by
  let r : ℝ := (√2)⁻¹*2^θ
  have hr : 0 ≤ r := by positivity
  have hr₁ : r < 1 := by
    have h₂ : (2 : ℝ)^θ < √2 := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two h₁
    unfold r
    rw [inv_mul_lt_iff₀ (by positivity),mul_one]
    exact h₂
  have h₂ (k : ℕ) : ∫⁻ ω, ENNReal.ofReal ((√2)⁻¹^k)*seenSum x g (2^k) ω ∂Measure.infinitePi (fun _ : ℕ => P) ≤ ENNReal.ofReal (r^k)*∑' j, g j*(P {x j})^θ := by
    rw [lintegral_const_mul _ (measurable_seenSum x g _)]
    refine (mul_le_mul_right (lintegral_infinitePi_le P hθ (by linarith) x g _) _).trans
        (le_of_eq ?_)
    rw [← mul_assoc]
    congr 1
    have h₃ : (((2^k : ℕ) : ℝ≥0∞))^θ = ENNReal.ofReal ((2^θ)^k) := by
      rw [← ENNReal.ofReal_natCast,ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hθ,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),mul_comm θ]
    rw [h₃,← ENNReal.ofReal_mul (by positivity),← mul_pow]
  have h₃ : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((√2)⁻¹^k)*seenSum x g (2^k) ω ∂Measure.infinitePi (fun _ : ℕ => P) ≠ ∞ := by
    rw [lintegral_tsum fun k => ((measurable_seenSum x g _).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h₂)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hg
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hr k) (summable_geometric_of_lt_one hr hr₁)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun k => (measurable_seenSum x g _).const_mul _) h₃] with ω h
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem distinctSum_le_seenSum {J : Type*} {x : J → S} {f : S → ℝ} {ω : ℕ → S} (hf : ∀ y, 0 ≤ f y) (hω : ∀ i, ω i ∈ range x) (n : ℕ) : ENNReal.ofReal (distinctSum f ω n) ≤ seenSum x (fun j => ENNReal.ofReal (f (x j))) n ω := by
  classical
  choose c hc using hω
  have : Nonempty J := ⟨c 0⟩
  unfold distinctSum
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => hf y]
  have h₁ (y : S) (hy : y ∈ (Finset.range n).image ω) : ∃ j, x j = y ∧ ∃ i < n, ω i = x j := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨c i,hc i,i,Finset.mem_range.mp hi,(hc i).symm⟩
  choose! d hd hd' using h₁
  have h₂ : Set.InjOn d ((Finset.range n).image ω : Set S) := fun y hy z hz h => by rw [← hd y hy,← hd z hz,h]
  refine le_trans (le_of_eq ?_) (sum_le_tsum (((Finset.range n).image ω).image d))
  rw [Finset.sum_image h₂]
  refine Finset.sum_congr rfl fun y hy => ?_
  beta_reduce
  rw [indicator_of_mem (s := {ω : ℕ → S | ∃ i < n, ω i = x (d y)}) (hd' y hy),hd y hy]

/-- For almost every sequence, the sum over the different observations is of smaller order than `√n`. -/
theorem ae_tendsto_distinctSum_div_sqrt {J : Type*} [Countable J] (P : Measure S)
    [IsProbabilityMeasure P] (x : J → S) (hx : P (range x)ᶜ = 0) {f : S → ℝ} (hf : ∀ y, 0 ≤ f y)
      {θ : ℝ} (hθ : 0 ≤ θ) (h₁ : θ < 1/2)
    (hs : Summable fun j => f (x j)*(P.real {x j})^θ) : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), Tendsto (fun n : ℕ => distinctSum f ω n/√n) atTop (𝓝 0) := by
  have hg : ∑' j, ENNReal.ofReal (f (x j))*(P {x j})^θ ≠ ∞ := by
    have h (j : J) : ENNReal.ofReal (f (x j))*(P {x j})^θ = ENNReal.ofReal (f (x j)*(P.real {x j})^θ) := by
      rw [ENNReal.ofReal_mul (hf _),← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hθ,ofReal_measureReal]
    rw [tsum_congr h,← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hf _) (by positivity)) hs]
    exact ENNReal.ofReal_ne_top
  have h₂ : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), ∀ i, ω i ∈ range x := ae_all_iff.mpr fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).quasiMeasurePreserving.ae (p := fun y => y ∈ range x) hx
  filter_upwards [ae_tendsto_seenSum_powers P hθ h₁ x _ hg,h₂] with ω h₃ h₄
  have h₅ : Tendsto (fun k : ℕ => ENNReal.ofReal (√2)*(ENNReal.ofReal ((√2)⁻¹^(k+1))*seenSum x (fun j => ENNReal.ofReal (f (x j))) (2^(k+1)) ω)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (h₃.comp (tendsto_add_atTop_nat 1)) (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (√2))
  have h₆ : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop := tendsto_atTop.mpr fun k => (eventually_ge_atTop (2^k)).mono fun n hn => Nat.le_log_of_pow_le one_lt_two hn
  have h₇ : Tendsto (fun n : ℕ => ENNReal.ofReal (distinctSum f ω n/√n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h₅.comp h₆) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    let k := Nat.log 2 n
    have hk : 2^k ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have hk₁ : n ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self one_lt_two n).le
    have h₈ : (√(n : ℝ))⁻¹ ≤ √2*(√2)⁻¹^(k+1) := by
      have h₉ : √2^k ≤ √(n : ℝ) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
        exact_mod_cast hk
      have h₀ : √2*(√2)⁻¹^(k+1) = (√2^k)⁻¹ := by
        rw [pow_succ,inv_pow]
        field_simp
      rw [h₀]
      exact inv_anti₀ (by positivity) h₉
    change ENNReal.ofReal (distinctSum f ω n/√n) ≤ ENNReal.ofReal (√2)*(ENNReal.ofReal ((√2)⁻¹^(k+1))*seenSum x (fun j => ENNReal.ofReal (f (x j))) (2^(k+1)) ω)
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),div_eq_inv_mul,ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal h₈) ((distinctSum_le_seenSum hf h₄ n).trans (seenSum_mono x _ ω hk₁))
  have h₈ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₇
  rw [ENNReal.toReal_zero] at h₈
  refine h₈.congr fun n => ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun y _ => hf y) (Real.sqrt_nonneg _))

/-- Polynomial bounds for the masses and for the function give the summability condition. -/
theorem exists_polynomial_summable {p : ℕ → ℝ} {f : ℕ → ℝ} {C D a b : ℝ} (hp : ∀ j, 0 ≤ p j)
    (hf : ∀ j, 0 ≤ f j) (hb : 0 ≤ b) (h₁ : ∀ j : ℕ, p j ≤ C*((j : ℝ)+1)^(-a))
      (h₂ : ∀ j : ℕ, f j ≤ D*((j : ℝ)+1)^b) (h : 2*b+2 < a) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1/2 ∧ Summable fun j => f j*(p j)^θ := by
  have hC : 0 ≤ C := (hp 0).trans (by simpa using h₁ 0)
  have hD : 0 ≤ D := (hf 0).trans (by simpa using h₂ 0)
  have ha : 0 < a := by linarith
  have h₃ : (b+1)/a < 1/2 := by
    rw [div_lt_iff₀ ha]
    linarith
  obtain ⟨θ,h₄,h₅⟩ := exists_between h₃
  have hθ : 0 < θ := (div_nonneg (by linarith) ha.le).trans_lt h₄
  rw [div_lt_iff₀ ha] at h₄
  refine ⟨θ,hθ.le,h₅,?_⟩
  have h₆ : Summable fun j : ℕ => D*C^θ*((j : ℝ)+1)^(b-a*θ) := by
    refine Summable.mul_left _ ?_
    have h₇ := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (show b-a*θ < -1 by linarith))
    refine h₇.congr fun j => ?_
    push_cast
    rfl
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hf j) (Real.rpow_nonneg (hp j) _)) (fun j => ?_) h₆
  have hj : (0 : ℝ) < (j : ℝ)+1 := by positivity
  refine (mul_le_mul (h₂ j) (Real.rpow_le_rpow (hp j) (h₁ j) hθ.le) (Real.rpow_nonneg (hp j) _) (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow hC (by positivity),← Real.rpow_mul hj.le,sub_eq_add_neg b,Real.rpow_add hj]
  ring_nf

end NonparametricBayes.DistinctGrowth
