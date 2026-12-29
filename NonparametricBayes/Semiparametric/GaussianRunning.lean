/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.OrderedSeries
public import NonparametricBayes.Semiparametric.SequenceCoupling
public import Mathlib.Probability.Independence.InfinitePi

/-! # Independent Gaussian partial sums
GV (2017), Theorem 12.17, pp. 385–386. Summable variances imply an almost-sure ordered limit, also for degenerate coordinates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ} {v : ℕ → ℝ≥0}

theorem hasLaw_sum_range (hm : ∀ i, Measurable (f i)) (hi : iIndepFun f μ)
    (hf : ∀ i, HasLaw (f i) (gaussianReal 0 (v i)) μ) (n : ℕ) :
    HasLaw (∑ i ∈ Finset.range n, f i) (gaussianReal 0 (∑ i ∈ Finset.range n, v i)) μ := by
  induction n with
  | zero =>
    refine ⟨by rw [Finset.range_zero,Finset.sum_empty];exact aemeasurable_const,?_⟩
    simp [gaussianReal_zero_var,show (0 : Ω → ℝ) = fun _ => 0 from rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact ⟨ih.aemeasurable.add (hf n).aemeasurable,by
      simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun
        (hi.indepFun_sum_range_succ hm n) ih (hf n)⟩

theorem gaussian_one_le {g : Ω → ℝ} {u : ℝ≥0}
    (hg : HasLaw g (gaussianReal 0 u) μ) : eLpNorm g 1 μ ≤ 1 + (u:ℝ≥0∞) := by
  have he := normal_affine_mse_eq 0 0 1 u
  simp only [zero_add,sub_zero,one_mul,one_pow,zero_pow (by decide : 2 ≠ 0),
    ENNReal.ofReal_coe_nnreal] at he
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aemeasurable.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ x, 1 + ENNReal.ofReal (g x ^ 2) ∂μ := by
      apply lintegral_mono
      intro x
      change ‖g x‖ₑ ≤ 1 + ENNReal.ofReal (g x ^ 2)
      rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_one,← ENNReal.ofReal_add
        (by norm_num) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by rw [abs_le];constructor <;> nlinarith [sq_nonneg (g x-1),sq_nonneg (g x+1)])
    _ = _ := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      rw [← hg.map_eq,lintegral_map' (by fun_prop) hg.aemeasurable] at he
      rw [he]

theorem ae_sumsTo_independent_gaussian (hm : ∀ i, Measurable (f i)) (hi : iIndepFun f μ)
    (hf : ∀ i, HasLaw (f i) (gaussianReal 0 (v i)) μ) (hv : Summable fun i => (v i:ℝ)) :
    ∀ᵐ x ∂μ, sumsTo (fun i => f i x) (ordered fun i => f i x) := by
  refine ae_sumsTo_running (R := 1+(∑' i, (v i:ℝ)).toNNReal)
    (fun i => (hm i).stronglyMeasurable) hi ?_ ?_ ?_
  · intro i
    have h : Integrable id (gaussianReal 0 (v i)) :=
      (memLp_id_gaussianReal' 1 (by norm_num)).integrable (by norm_num)
    rw [← (hf i).map_eq] at h
    exact h.comp_aemeasurable (hm i).aemeasurable
  · intro i
    have h := integral_id_gaussianReal (μ := 0) (v := v i)
    rw [← (hf i).map_eq,integral_map (hm i).aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x) (μ.map (f i)) from
        measurable_id.aestronglyMeasurable)] at h
    exact h
  intro n
  have he : running f n = ∑ i ∈ Finset.range (n+1), f i := by
    funext x
    simp [running,Finset.sum_apply]
  rw [he,ENNReal.coe_add,ENNReal.coe_one]
  refine (gaussian_one_le (hasLaw_sum_range hm hi hf (n+1))).trans
    (add_le_add_right (ENNReal.coe_le_coe.mpr ?_) _)
  rw [← NNReal.coe_le_coe,NNReal.coe_sum,Real.coe_toNNReal _ (by positivity)]
  exact hv.sum_le_tsum _ (fun i _ => (v i).coe_nonneg)

end NonparametricBayes.WhiteNoise
