/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.PosteriorLowerMean
public import NonparametricBayes.Selection.LossLevels

/-! # Support of undersmoothed series above the summability threshold
Agapiou, Castillo, and Egels, arXiv:2505.15543v2, Theorem 2 and Remark 3, PDF p. 8. A polynomial tail of
order ρ gives all positive moments strictly below ρ. In the
basic case only the order-one tail is assumed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

open scoped Topology

variable {H : Measure ℝ} [IsProbabilityMeasure H] {A q ρ : ℝ}

theorem weak_moment_ne_top (_ha : 0 ≤ A)
    (h : ∀ u : ℝ, 1 ≤ u → H (exceed u) ≤ ENNReal.ofReal (A/u^ρ))
    (hp : 0 < q) (hu : q < ρ) : moment H q ≠ ∞ := by
  let a := fun i : ℕ => ((2:ℝ)^i)^q
  let v := fun i : ℕ => ENNReal.ofReal (A/((2:ℝ)^i)^ρ)
  let R : Kernel ℝ ℝ := Kernel.const _ H
  have hR : IsMarkovKernel R := by unfold R;infer_instance
  let D := fun x : ℝ => |x|^q
  have hd : Measurable D := (continuous_abs.rpow_const fun _ => Or.inr hp.le).measurable
  have he (x) : ∃ k, D x ≤ a k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1:ℝ) < 2)
    exact ⟨k,rpow_le_rpow (abs_nonneg _) hk.le hp.le⟩
  have hh (i) : (∫⁻ y, R y {x | a i < D x} ∂H) ≤ v i := by
    simp only [R,Kernel.const_apply,lintegral_const,measure_univ,mul_one]
    refine le_trans (measure_mono ?_) (h ((2:ℝ)^i) (one_le_pow₀ (by norm_num)))
    intro x hx
    exact lt_of_not_ge (fun he => (not_le_of_gt hx) (rpow_le_rpow (abs_nonneg _) he hp.le))
  have hb := posterior_levels_le he hd hh
  simp only [R,Kernel.const_apply,lintegral_const,measure_univ,mul_one] at hb
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,?_⟩) hb
  have ht : Summable (fun i : ℕ => (2:ℝ)^q*A*((2:ℝ)^(q-ρ))^i) :=
    (summable_geometric_of_lt_one (by positivity)
      (rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (by linarith : q-ρ < 0))).mul_left _
  have hi (i : ℕ) : ENNReal.ofReal (a (i+1)) * v i =
      ENNReal.ofReal ((2:ℝ)^q*A*((2:ℝ)^(q-ρ))^i) := by
    unfold a v
    rw [← ENNReal.ofReal_mul (by positivity),pow_succ,mul_rpow (by positivity) (by norm_num),
      rpow_sub (by norm_num : (0:ℝ) < 2),div_pow]
    have he' (s : ℝ) : ((2:ℝ)^s)^i = ((2:ℝ)^i)^s := by
      rw [← rpow_mul_natCast (by norm_num),← rpow_natCast_mul (by norm_num),mul_comm]
    rw [he',he']
    congr 1
    ring
  simp_rw [hi]
  exact ht.tsum_ofReal_ne_top

theorem WeakTail.moment_ne_top (h : WeakTail H A) (hp : 0 < q) (hu : q < 1) :
    HeavyTailedSeries.moment H q ≠ ∞ :=
  weak_moment_ne_top (zero_le_one.trans h.1) (fun u h₁ => by
    rw [rpow_one];exact h.2 _ (zero_lt_one.trans_le h₁)) hp hu

theorem series_square_ne_top {f : ℕ → ℝ} (hp : 0 < q) (hq : q ≤ 2) (hf : seriesPower q f ≠ ∞) :
    seriesPower 2 f ≠ ∞ := by
  have hh := ENNReal.summable_toReal hf
  have hs : Summable (fun i => |f i|^q) := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ |f _|^q)] using hh
  have hu : Summable (fun i => |f i|^(2:ℝ)) := by
    refine hs.of_norm_bounded_eventually_nat ?_
    filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with i hi
    have he : |f i| ≤ 1 := le_of_not_gt fun h => hi.not_ge (one_le_rpow h.le hp.le)
    rw [Real.norm_of_nonneg (by positivity)]
    exact rpow_le_rpow_of_exponent_ge' (abs_nonneg _) he hp.le hq
  exact hu.tsum_ofReal_ne_top

end NonparametricBayes.HeavyTailedSeries
