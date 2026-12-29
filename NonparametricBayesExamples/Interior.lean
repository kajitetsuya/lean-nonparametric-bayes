/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.IIDContraction
public import NonparametricBayesExamples.InteriorGeometry

/-! # Interior Bernoulli contraction via testing, entropy, and a log-tail witness

Application of the probability argument of GV (2017), Theorem 8.9, pp. 197–198.
The witness can be much narrower than the testing scale. This example deliberately
retains the logarithmic loss of global entropy. Compare `NonparametricBayesExamples.Bernoulli`.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes.Examples
open Hellinger

/-- Squared rate used in the global-cover argument. -/
def logBudget (n : ℕ) : ℝ := Real.log ((n:ℝ)+1) / n

theorem logBudget_mul {n : ℕ} (hn : 0 < (n:ℝ)) :
    n * logBudget n = Real.log ((n:ℝ)+1) := by
  unfold logBudget
  field_simp

theorem logBudget_diverges : Tendsto (fun n : ℕ => n * logBudget n) atTop atTop := by
  have he : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (logBudget_mul (by exact_mod_cast hn : 0 < (n:ℝ))).symm

theorem logBudget_vanishes : Tendsto (fun n => Real.sqrt (logBudget n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / ((n:ℝ)+1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h₂ : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hg : Tendsto logBudget atTop (𝓝 0) := by
    have h := h₁.mul h₂
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold logBudget
    field_simp
  simpa using hg.sqrt

private theorem budget_dominates (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal c * ENNReal.ofReal (2 / n) <
      ENNReal.ofReal (logBudget n) := by
  filter_upwards [logBudget_diverges.eventually (eventually_gt_atTop (2*c)),
    eventually_gt_atTop (0:ℕ)] with n he hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← ENNReal.ofReal_mul hc.le]
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
  rw [← mul_div_assoc, div_lt_iff₀ hn']
  linarith

/-- The global entropy rate for any fixed interior truth, with the uniform
prior on the whole closed interval. The prior need not restrict its support
to an interval on which likelihood ratios are uniformly bounded. -/
theorem coin_interior_contracts {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    Contracts atTop (fun n => flips n p) (fun n => posterior (flips n) uniformPrior)
      (fun _ θ => ENNReal.ofReal |p-θ|) (fun n => ENNReal.ofReal (Real.sqrt (logBudget n))) := by
  have hu : IsProbabilityMeasure uniformPrior := ⟨by
    rw [uniformPrior, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num⟩
  let a := min p ((1-p)/2)
  have ha : 0 < a := lt_min hp.1 (half_pos (sub_pos.mpr hp.2))
  have ha1 : a < 1 := (min_le_left _ _).trans_lt hp.2
  have hc : 1 < a⁻¹ := (one_lt_inv₀ ha).mpr ha1
  let W := fun n : ℕ => Icc p (p + 1 / ((n:ℝ)+1))
  let A := fun n : ℕ => {θ : ℝ | 12 * Real.sqrt (logBudget n) < |p-θ|}
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ 2 < n * logBudget n ∧
      0 < logBudget n ∧ 1 / ((n:ℝ)+1) ≤ a := by
    filter_upwards [eventually_gt_atTop (0:ℕ), logBudget_diverges.eventually (eventually_gt_atTop 2),
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds ha)]
      with n hn ht hδ
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    exact ⟨hn', ht, div_pos (Real.log_pos (by linarith)) hn', hδ.le⟩
  refine contracts_iid_of_geometry (P := coin p) (M := Measure.count)
    (π := fun _ => uniformPrior) (K := flips) (R := fun n => posterior (flips n) uniformPrior)
    (fun n => isPosterior_canonical) coin (fun _ _ => rfl)
    (absolutelyContinuous_count _) (fun _ => absolutelyContinuous_count _)
      (fun θ => ENNReal.ofReal |p-θ|) A
    (fun _ => Icc 0 1) W (fun n => measurableSet_lt measurable_const (by fun_prop))
    (w := logBudget) (ε := fun n => Real.sqrt (logBudget n)) (C := 1) (D := 12)
    zero_le_one ?_ logBudget_diverges ?_ ?_ hc (fun n => ENNReal.ofReal (2 / n))
    (fun _ => 0) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hpos] with n hn
    exact ⟨Real.sqrt_pos.mpr hn.2.2.1, hn.2.2.1.le, (Real.sq_sqrt hn.2.2.1.le).ge⟩
  · exact .of_forall fun n θ hθ => by
      change ENNReal.ofReal 12 * ENNReal.ofReal _ < ENNReal.ofReal _ at hθ
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 12)] at hθ
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp hθ).1
  · filter_upwards [hpos] with n hn
    have hs : W n ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc hp.1.le (by linarith [hn.2.2.2, show a ≤ (1-p)/2 from min_le_right _ _, hp.2])
    refine ⟨measurableSet_Icc, ?_⟩
    rw [uniformPrior, Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hs,
      one_mul, logBudget_mul hn.1, Real.exp_neg, Real.exp_log (by positivity)]
    unfold W
    rw [Real.volume_Icc, add_sub_cancel_left, one_div]
  · filter_upwards [hpos] with n hn
    intro θ hθ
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
    · apply (tailLogMoment_eq_zero_of_atoms _ _ ha _ 2).le
      intro x
      cases x
      · rw [coin_false hθ', ENNReal.toReal_ofReal (sub_nonneg.mpr hθ'.2)]
        exact h₃
      · rw [coin_true hθ', ENNReal.toReal_ofReal hθ'.1]
        exact le_trans (min_le_left _ _) h₁
  · simpa only [mul_zero, add_zero] using budget_dominates _ (klUpperCoeff_pos a⁻¹)
  · simpa only [add_zero] using budget_dominates _ (variationUpperCoeff_pos hc (by norm_num : (0:ℝ)<2))
  · exact .of_forall fun n => by
      rw [uniformPrior, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self,
        measure_empty]
      exact bot_le
  · filter_upwards [hpos] with n hn
    rw [Real.sq_sqrt hn.2.2.1.le]
    apply coin_cells hn.1 hn.2.1.le
    rw [logBudget_mul hn.1, Real.exp_log (by positivity)]
  · filter_upwards [hpos] with n hn
    intro θ hθ
    have h : 12 * Real.sqrt (logBudget n) < |p-θ| := hθ.1
    have he := pow_le_pow_left₀ (by positivity) h.le 2
    rw [mul_pow] at he
    linarith [coin_sq_lower ⟨hp.1.le,hp.2.le⟩ hθ.2, sq_nonneg (Real.sqrt (logBudget n))]

end NonparametricBayes.Examples
