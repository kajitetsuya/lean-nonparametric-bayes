/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.Quadratic
public import NonparametricBayes.Hellinger.KL
public import Mathlib.Probability.Moments.SubGaussian

/-! # KL and Hellinger distance from oscillation of the log likelihood
GV (2017), Lemma 2.5 (i)–(iii), p. 17. Hoeffding's lemma removes
the exponential factors. The interval center need not be zero.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem log_oscillation (ha : P ≪ Q) (hb : Q ≪ P)
    {c M : ℝ} (hm : 0 ≤ M) (h : ∀ᵐ x ∂P, |llr P Q x - c| ≤ M) :
    hellingerSq P Q ≤ ENNReal.ofReal (M^2/2) ∧
    kl P Q ≤ ENNReal.ofReal (M^2/2) ∧
    (∀ᵐ x ∂P, |llr P Q x| ≤ 2*M) ∧
    ∀ k : ℝ, 0 < k → logMoment P Q k ≤ ENNReal.ofReal ((2*M)^k) := by
  have hI : ∀ᵐ x ∂P, llr P Q x ∈ Icc (c-M) (c+M) := by
    filter_upwards [h] with x hx
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    exact ⟨by linarith,by linarith⟩
  have hi := Integrable.of_mem_Icc _ _ (measurable_llr P Q).aemeasurable hI
  have hf : FiniteKL P Q := lt_top_iff_ne_top.mpr (InformationTheory.klDiv_ne_top_iff.mpr ⟨ha,hi⟩)
  have he := kl_toReal_eq_integral_llr P Q hf
  have hd : ∀ᵐ x ∂P, Real.exp (-llr P Q x) = (Q.rnDeriv P x).toReal := exp_neg_llr ha
  have hmean := (Measure.integral_toReal_rnDeriv hb).trans probReal_univ
  have hcm : |c| ≤ M := by
    have h1 := integral_mono_ae hi (integrable_const (c+M))
      (hI.mono fun _ hx => hx.2)
    rw [integral_const,probReal_univ,one_smul,← he] at h1
    have h2 : (∫ x, (Q.rnDeriv P x).toReal ∂P) ≤ ∫ _ : X, Real.exp (M-c) ∂P := by
      refine integral_mono_ae Measure.integrable_toReal_rnDeriv (integrable_const _) ?_
      filter_upwards [hd,hI] with x hx hx'
      rw [← hx]
      exact Real.exp_le_exp.mpr (by linarith [hx'.1])
    rw [hmean,integral_const,probReal_univ,one_smul,Real.one_le_exp_iff] at h2
    exact abs_le.mpr ⟨by linarith [show 0 ≤ (kl P Q).toReal from ENNReal.toReal_nonneg],by linarith⟩
  have hll : ∀ᵐ x ∂P, |llr P Q x| ≤ 2*M := by
    filter_upwards [h] with x hx
    linarith [abs_sub_abs_le_abs_sub (llr P Q x) c]
  have hn : ∀ᵐ x ∂P, -llr P Q x ∈ Icc (-c-M) (-c+M) := by
    filter_upwards [hI] with x hx
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hg := (hasSubgaussianMGF_of_mem_Icc (X := fun x => -llr P Q x)
    (measurable_llr P Q).neg.aemeasurable hn).mgf_le 1
  have hmg : mgf (fun x => -llr P Q x - ∫ y, -llr P Q y ∂P) P 1 =
      Real.exp ((kl P Q).toReal) := by
    rw [mgf,integral_neg,← he]
    simp only [one_mul,sub_neg_eq_add,Real.exp_add]
    rw [integral_mul_const,integral_congr_ae hd,hmean,one_mul]
  rw [hmg,Real.exp_le_exp] at hg
  have hg' : (kl P Q).toReal ≤ M^2/2 := by
    rw [show -c+M-(-c-M) = 2*M by ring] at hg
    simpa [Real.norm_eq_abs,abs_of_nonneg hm,abs_of_nonneg (show 0 ≤ 2*M by positivity)] using hg
  have hk : kl P Q ≤ ENNReal.ofReal (M^2/2) :=
    (ENNReal.ofReal_toReal hf.ne).symm.le.trans (ENNReal.ofReal_le_ofReal hg')
  refine ⟨(hellingerSq_le_kl _ _).trans hk,hk,hll,?_⟩
  intro k hpos
  rw [logMoment,ite_eq_left ha]
  refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((2*M)^k)) ?_) (by simp)
  exact hll.mono fun x hx => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hx hpos.le)

end NonparametricBayes
