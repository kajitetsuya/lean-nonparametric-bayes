/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayesExamples.Interior
public import NonparametricBayes.Contraction.StrongIID
public import Mathlib.Analysis.PSeries

/-!
# Almost sure contraction for every interior Bernoulli truth

GV (2017), pp. 197–198, 230. Use the common infinite product and exponential
errors rather than a high-order KL neighborhood. No global likelihood bound.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.Examples
open Hellinger

/-- Error margins 2 log(n+1) give a summable exponential sequence. -/
theorem summable_exp_log_margin :
    Summable (fun n : ℕ => Real.exp (-(2 * Real.log ((n:ℝ)+1)))) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).comp_injective
    (show Function.Injective (fun n : ℕ => n+1) from Nat.succ_injective)
  apply hs.congr
  intro n
  dsimp only [Function.comp_apply]
  rw [Real.exp_neg, show (2:ℝ) = ↑(2:ℕ) by norm_num, Real.exp_natCast_mul,
    Real.exp_log (by positivity), one_div]
  push_cast
  rfl

/-- For every fixed p in (0,1), all diverging multipliers work on the same
probability-one event under the infinite product law. -/
theorem coin_interior_strong {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    StrongContracts (Measure.infinitePi fun _ : ℕ => coin p)
      (fun n ω => fun i : Fin n => ω i) (fun n => posterior (flips n) uniformPrior)
      (fun _ θ => ENNReal.ofReal |p-θ|) (fun n => ENNReal.ofReal (Real.sqrt (logBudget n))) := by
  have hu : IsProbabilityMeasure uniformPrior := ⟨by
    rw [uniformPrior, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num⟩
  let a := min p ((1-p)/2)
  have ha : 0 < a := lt_min hp.1 (half_pos (sub_pos.mpr hp.2))
  have ha1 : a < 1 := (min_le_left _ _).trans_lt hp.2
  have hc : 1 < a⁻¹ := (one_lt_inv₀ ha).mpr ha1
  let W := fun n : ℕ => Icc p (p + 1 / ((n:ℝ)+1))
  let A := fun n : ℕ => {θ : ℝ | 16 * Real.sqrt (logBudget n) < |p-θ|}
  let L := fun n : ℕ => Real.log ((n:ℝ)+1)
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ 2 < n * logBudget n ∧
      0 < logBudget n ∧ 1 / ((n:ℝ)+1) ≤ a := by
    filter_upwards [eventually_gt_atTop (0:ℕ), logBudget_diverges.eventually (eventually_gt_atTop 2),
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds ha)]
      with n hn ht hδ
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    exact ⟨hn', ht, div_pos (Real.log_pos (by linarith)) hn', hδ.le⟩
  refine strong_iid_of_geometry (P := coin p) (M := Measure.count)
    (π := fun _ => uniformPrior) (K := flips) (R := fun n => posterior (flips n) uniformPrior)
    (measurePreserving_prefix (coin p)) (fun _ => isPosterior_canonical) coin (fun _ _ => rfl)
    (absolutelyContinuous_count _) (fun _ => absolutelyContinuous_count _)
      (fun θ => ENNReal.ofReal |p-θ|) A (fun _ => Icc 0 1)
    W (fun n => measurableSet_lt measurable_const (by fun_prop)) (ε := fun n => Real.sqrt (logBudget n))
    (D := 16) (B := 9) ?_ ?_ hc (δ := 1) zero_lt_one le_rfl L (fun n => 4 * L n)
    (fun n => 2 * L n) (fun n => 2 / (n:ℝ)) (fun _ => 0) summable_exp_log_margin
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hpos] with n hn using Real.sqrt_pos.mpr hn.2.2.1
  · exact .of_forall fun n θ hθ => by
      change ENNReal.ofReal 16 * ENNReal.ofReal _ < ENNReal.ofReal _ at hθ
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16)] at hθ
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp hθ).1
  · filter_upwards [hpos] with n hn
    have hs : W n ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc hp.1.le (by linarith [hn.2.2.2, show a ≤ (1-p)/2 from min_le_right _ _, hp.2])
    refine ⟨measurableSet_Icc, ?_⟩
    unfold L W
    rw [uniformPrior, Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hs,
      Real.exp_neg, Real.exp_log (by positivity), Real.volume_Icc, add_sub_cancel_left, one_div]
  · filter_upwards [hpos] with n hn
    refine ⟨by positivity, le_rfl, fun θ hθ => ?_⟩
    have h₁ : p ≤ θ := hθ.1
    have h₂ : θ ≤ p + 1/((n:ℝ)+1) := hθ.2
    have h₃ : a ≤ 1-θ := by linarith [hn.2.2.2, show a ≤ (1-p)/2 from min_le_right _ _]
    have hθ' : θ ∈ Icc (0:ℝ) 1 := ⟨hp.1.le.trans h₁, by linarith⟩
    constructor
    · have he := coin_sq_le ⟨hp.1.le,hp.2.le⟩ hθ'
      rw [abs_of_nonpos (sub_nonpos.mpr h₁)] at he
      have hl := one_div_le_one_div_of_le hn.1 (le_add_of_nonneg_right zero_le_one)
      have hf : hellingerSq (coin p) (coin θ) ≠ ∞ :=
        ne_top_of_le_ne_top (by norm_num) (hellingerSq_le_two _ _)
      rw [← ENNReal.ofReal_toReal hf]
      apply ENNReal.ofReal_le_ofReal
      rw [show (2:ℝ) / n = 2 * (1 / (n:ℝ)) by ring]
      linarith
    · rw [ENNReal.ofReal_zero]
      apply le_of_eq
      apply tailPower_zero_of_log hc (k := 2)
      apply tailLogMoment_eq_zero_of_atoms _ _ ha
      intro x
      cases x
      · rw [coin_false hθ', ENNReal.toReal_ofReal (sub_nonneg.mpr hθ'.2)]
        exact h₃
      · rw [coin_true hθ', ENNReal.toReal_ofReal hθ'.1]
        exact le_trans (min_le_left _ _) h₁
  · filter_upwards [hpos, hL.eventually (eventually_ge_atTop
      (logMGFBudget a⁻¹ 1 2 0))] with n hn ht
    have hne := hn.1.ne'
    have he : (n:ℝ) * logMGFBudget a⁻¹ 1 (2 / n) 0 = logMGFBudget a⁻¹ 1 2 0 := by
      unfold logMGFBudget
      field_simp
      ring
    rw [he]
    linarith [Real.log_nonneg (show (1:ℝ) ≤ n+1 by simp),
      show L n = Real.log ((n:ℝ)+1) from rfl]
  · exact .of_forall fun n => by
      rw [uniformPrior, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
      exact bot_le
  · filter_upwards [hpos,hL.eventually (eventually_ge_atTop (Real.log 4))] with n hn h
    rw [Real.sq_sqrt hn.2.2.1.le]
    linarith [hn.2.1, show (n:ℝ) * logBudget n = L n from logBudget_mul hn.1]
  · filter_upwards [hpos] with n hn
    rw [Real.sq_sqrt hn.2.2.1.le]
    linarith [hn.2.1, show (n:ℝ) * logBudget n = L n from logBudget_mul hn.1]
  · filter_upwards [hpos] with n hn
    rw [Real.sq_sqrt hn.2.2.1.le]
    apply coin_cells hn.1 hn.2.1.le
    rw [logBudget_mul hn.1, Real.exp_log (by positivity)]
  · filter_upwards [hpos] with n hn
    intro θ hθ
    have h : 16 * Real.sqrt (logBudget n) < |p-θ| := hθ.1
    have he := pow_le_pow_left₀ (by positivity) h.le 2
    rw [mul_pow] at he
    linarith [coin_sq_lower ⟨hp.1.le,hp.2.le⟩ hθ.2, sq_nonneg (Real.sqrt (logBudget n))]

end NonparametricBayes.Examples
