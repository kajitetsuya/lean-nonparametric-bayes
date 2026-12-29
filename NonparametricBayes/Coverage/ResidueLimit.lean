/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.GaussianResidue

/-! # Ordered convergence of weighted Gaussian quadratic forms
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equation (A.1), p. 35. The finite bound holds for arbitrary signed arrays. The convergence argument works at fixed precision and does not require summable standard deviations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise

theorem finite_measurable (a b : Seq) (N : ℕ) : Measurable (finiteResidue a b N) :=
  Finset.measurable_fun_sum _ fun i _ => residue_measurable a b i

theorem lintegral_standard_le (a b : Seq) (N : ℕ) :
    (∫⁻ z, ‖finiteResidue a b N z‖ₑ ∂standard ℕ) ≤
      ENNReal.ofReal (√(∑ i ∈ Finset.range N, (b i^2+2*a i^2))) := by
  obtain ⟨hi,he⟩ := prefix_moment a b N
  have hm : AEStronglyMeasurable (finiteResidue a b N) (standard ℕ) :=
    (finite_measurable a b N).aestronglyMeasurable
  have hp := (memLp_two_iff_integrable_sq hm).mpr hi
  have hh := variance_nonneg (fun z => ‖finiteResidue a b N z‖) (standard ℕ)
  rw [variance_eq_sub hp.norm] at hh
  simp only [Pi.pow_apply,Real.norm_eq_abs,sq_abs,he] at hh
  simp only [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal (hp.integrable (by norm_num)).abs
    (ae_of_all _ fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (sub_nonneg.mp hh))

theorem ae_exists_sumsTo_residue {a b : Seq} (h : Summable fun i => b i^2+2*a i^2) :
    ∀ᵐ z ∂standard ℕ, ∃ x, sumsTo (fun i => residue a b i z) x := by
  let B := √(∑' i, (b i^2+2*a i^2))
  have hm := fun i => (residue_measurable a b i).stronglyMeasurable
  have hh (n) : eLpNorm (running (residue a b) n) 1 (standard ℕ) ≤ (B.toNNReal:ℝ≥0∞) := by
    change eLpNorm (finiteResidue a b (n+1)) 1 _ ≤ ENNReal.ofReal B
    rw [eLpNorm_one_eq_lintegral_eNorm (finite_measurable _ _ _).aestronglyMeasurable]
    exact (lintegral_standard_le a b (n+1)).trans (ENNReal.ofReal_le_ofReal (sqrt_le_sqrt
      (h.sum_le_tsum _ fun i _ => by positivity)))
  exact (ae_sumsTo_running hm (iIndepFun_residue a b)
    (fun i => (memLp_residue_and_variance_residue_eq a b i).1.integrable (by norm_num))
    (integral_standard_eq_zero a b) hh).mono fun _ h₀ => ⟨_,h₀⟩

theorem ae_exists_sumsTo_sq_sub_one {a : Seq} (h : Summable fun i => a i^2) :
    ∀ᵐ z ∂standard ℕ, ∃ x, sumsTo (fun i => a i*(z i^2-1)) x := by
  have hh : Summable (fun i => (0:ℝ)^2+2*a i^2) := by simpa using h.mul_left 2
  simpa only [residue,quadraticNoise,zero_mul,add_zero] using
    ae_exists_sumsTo_residue (a := a) (b := fun _ => 0) hh

end NonparametricBayes.AdaptiveCredibleBall
