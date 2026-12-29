/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.ProductMeasure
public import NonparametricBayes.SpeciesSampling.DistinctAverages

/-! # Regularly varying counts of atoms
Used for Franssen and van der Vaart (2022), display (4) and Corollary 2(i), PDF p. 6–7. If the number of points with mass at least `1/u` is regularly varying in `u` with exponent smaller than one half, then a power of the masses with exponent smaller than one half is summable. Only the ratio at `2u` and `u` is used.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.RegularGrowth
open DistinctAverages

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The number of points with reciprocal mass at most `u`. -/
def atomCount (P : Measure S) (u : ℝ) : ℕ := {x | P.real {x} ≠ 0 ∧ 1/P.real {x} ≤ u}.ncard

omit [MeasurableSingletonClass S] in
theorem atomCount_set_eq (P : Measure S) {u : ℝ} (hu : 0 < u) :
    {x | P.real {x} ≠ 0 ∧ 1/P.real {x} ≤ u} = {x | u⁻¹ ≤ P.real {x}} := by
  ext x
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ : 0 < P.real {x} := lt_of_le_of_ne measureReal_nonneg h₁.symm
    exact inv_le_of_inv_le₀ h₃ (by rwa [one_div] at h₂)
  · intro h
    have h₃ : 0 < P.real {x} := (inv_pos.mpr hu).trans_le h
    exact ⟨h₃.ne',by rw [one_div]; exact inv_le_of_inv_le₀ hu h⟩

theorem finite_large (P : Measure S) [IsFiniteMeasure P] {ε : ℝ} (hε : 0 < ε) : {x | ε ≤ P.real {x}}.Finite := by
  have h := Measure.finite_const_le_meas_of_disjoint_iUnion P (ENNReal.ofReal_pos.mpr hε) (As := fun x : S => ({x} : Set S)) (fun x => measurableSet_singleton x) (fun x y h => disjoint_singleton.mpr h) (measure_ne_top _ _)
  refine h.subset fun x hx => ?_
  exact ENNReal.ofReal_le_of_le_toReal hx

/-- The counts grow at most like a power along powers of two. -/
theorem exists_count_powers_le {N : ℝ → ℕ} {κ : ℝ}
    (hN : Tendsto (fun u => (N (2*u) : ℝ)/N u) atTop (𝓝 (2^κ))) {κ' : ℝ} (hκ : κ < κ') :
    ∃ m : ℕ, ∀ k : ℕ, (N (2^(m+k)) : ℝ) ≤ (2^κ')^k*N (2^m) := by
  have h₁ := hN.eventually (gt_mem_nhds (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hκ))
  have h₀ : ∀ᶠ u in atTop, N u ≠ 0 := (hN.eventually (lt_mem_nhds (show (0 : ℝ) < 2^κ by positivity))).mono fun u hu h => by simp [h] at hu
  obtain ⟨U,hU⟩ := eventually_atTop.mp (h₁.and h₀)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt U one_lt_two
  refine ⟨m,fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h₂,h₃⟩ := hU (2^(m+k)) (hm.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_add_right m k)))
    have h₄ : (0 : ℝ) < N (2^(m+k)) := by exact_mod_cast Nat.pos_of_ne_zero h₃
    rw [div_lt_iff₀ h₄] at h₂
    have h₅ : (2 : ℝ)^(m+(k+1)) = 2*2^(m+k) := by ring
    rw [h₅]
    refine h₂.le.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans (le_of_eq ?_))
    ring

/-- A power of a mass is at most a sum over dyadic levels. -/
theorem power_le_levels {p θ : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hθ : 0 < θ) (m : ℕ) :
    ENNReal.ofReal (p^θ) ≤ {q : ℝ | ((2 : ℝ)^m)⁻¹ ≤ q}.indicator (fun _ => 1) p+∑' k : ℕ, {q : ℝ | ((2 : ℝ)^(m+(k+1)))⁻¹ ≤ q}.indicator (fun _ => ENNReal.ofReal (((2 : ℝ)^(-θ))^k)) p := by
  rcases hp.eq_or_lt with h | h
  · rw [← h,Real.zero_rpow hθ.ne',ENNReal.ofReal_zero]
    exact zero_le
  by_cases h₁ : ((2 : ℝ)^m)⁻¹ ≤ p
  · rw [indicator_of_mem (s := {q : ℝ | ((2 : ℝ)^m)⁻¹ ≤ q}) h₁]
    refine le_trans ?_ le_self_add
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hp hp₁ hθ.le)
  · have h₂ : ∃ k : ℕ, ((2 : ℝ)^(m+(k+1)))⁻¹ ≤ p := by
      obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt p⁻¹ (one_lt_two (α := ℝ))
      refine ⟨k,inv_le_of_inv_le₀ h (hk.le.trans (pow_le_pow_right₀ one_le_two (by omega)))⟩
    classical
    let k := Nat.find h₂
    have h₃ : ((2 : ℝ)^(m+(k+1)))⁻¹ ≤ p := Nat.find_spec h₂
    have h₄ : p ≤ ((2 : ℝ)^(m+k))⁻¹ := by
      rcases Nat.eq_zero_or_pos k with h₅ | h₅
      · rw [h₅]
        exact (not_le.mp h₁).le
      · have h₆ := Nat.find_min h₂ (Nat.sub_lt h₅ one_pos)
        have h₇ : Nat.find h₂-1+1 = k := Nat.sub_add_cancel h₅
        rw [h₇] at h₆
        exact (not_le.mp h₆).le
    refine le_trans ?_ (le_trans (le_tsum _ k) le_add_self)
    rw [indicator_of_mem (s := {q : ℝ | ((2 : ℝ)^(m+(k+1)))⁻¹ ≤ q}) h₃]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow hp (h₄.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_left k m)))) hθ.le).trans (le_of_eq ?_))
    rw [Real.inv_rpow (by positivity),← Real.rpow_natCast,← Real.rpow_mul (by norm_num),← Real.rpow_neg (by norm_num),← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    congr 1
    ring

/-- Regular variation with exponent below one half gives a summable power of the masses. -/
theorem exists_regular_summable (P : Measure S) [IsProbabilityMeasure P] {κ : ℝ} (hκ : κ < 1/2)
    (h : Tendsto (fun u => (atomCount P (2*u) : ℝ)/atomCount P u) atTop (𝓝 (2^κ))) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1/2 ∧ Summable fun x : atoms P => (P.real {(x : S)})^θ := by
  obtain ⟨κ',h₁,h₂⟩ := exists_between (max_lt hκ (show (0 : ℝ) < 1/2 by norm_num))
  obtain ⟨θ,h₃,h₄⟩ := exists_between h₂
  have hθ : 0 < θ := ((le_max_right _ _).trans_lt h₁).trans h₃
  have hF {u : ℝ} (hu : 0 < u) : {x | u⁻¹ ≤ P.real {x}}.Finite := finite_large P (inv_pos.mpr hu)
  obtain ⟨m,hm⟩ := exists_count_powers_le h ((le_max_left _ _).trans_lt h₁)
  have hc (k : ℕ) (c : ℝ≥0∞) : ∑' x : S, {q : ℝ | ((2 : ℝ)^k)⁻¹ ≤ q}.indicator (fun _ => c) (P.real {x}) = atomCount P (2^k)*c := by
    have h₅ : (0 : ℝ) < 2^k := by positivity
    have h₆ : ∑' x : S, {q : ℝ | ((2 : ℝ)^k)⁻¹ ≤ q}.indicator (fun _ => c) (P.real {x}) = ∑' x : S, {x | ((2 : ℝ)^k)⁻¹ ≤ P.real {x}}.indicator (fun _ => c) x := rfl
    rw [h₆,← tsum_subtype,ENNReal.tsum_set_const]
    unfold atomCount
    rw [atomCount_set_eq P h₅,← (hF h₅).cast_ncard_eq]
    rfl
  have h₅ : ∑' x : S, ENNReal.ofReal ((P.real {x})^θ) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun x => power_le_levels measureReal_nonneg measureReal_le_one hθ m)
    rw [tsum_add,tsum_comm,hc]
    simp_rw [hc]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,?_⟩
    let r : ℝ := 2^κ'*2^(-θ)
    have hr : 0 ≤ r := by positivity
    have hr₁ : r < 1 := by
      unfold r
      rw [← Real.rpow_add (by norm_num)]
      exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have h₆ : Summable fun k : ℕ => 2^κ'*(atomCount P (2^m) : ℝ)*r^k := (summable_geometric_of_lt_one hr hr₁).mul_left _
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k => (?_ : _ ≤ ENNReal.ofReal (2^κ'*(atomCount P (2^m) : ℝ)*r^k)))
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h₆]
      exact ENNReal.ofReal_ne_top
    · rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hm (k+1)) (by positivity)).trans (le_of_eq ?_))
      unfold r
      rw [mul_pow]
      ring
  refine ⟨θ,hθ.le,h₄,?_⟩
  have h₆ : Summable fun x : S => (P.real {x})^θ := by
    have h₇ := ENNReal.summable_toReal h₅
    refine h₇.congr fun x => ENNReal.toReal_ofReal (by positivity)
  exact h₆.subtype _

end NonparametricBayes.RegularGrowth
