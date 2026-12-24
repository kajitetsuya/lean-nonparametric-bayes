/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ProjectionExcess
public import NonparametricBayes.Variational.EntropyTransfer

/-! # A sufficient condition for KL support using a reciprocal tail
GV (2017), Theorem 7.1, pp. 165–166. Compare a proposed law
to any intermediate positive approximation, with no normalization
constraint on the latter.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X : Type*} [MeasurableSpace X] {P Q μ : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure μ]

theorem inverse_ratio_estimate (hp : P ≪ μ) (hq : Q ≪ μ)
    {s : X → ℝ≥0∞} (hm : Measurable s) (hs : ∀ᵐ x ∂P, s x ∈ Ioo (0:ℝ≥0∞) ∞)
    {δ : ℝ} (hδ : 0 < δ)
    (hi : Integrable (fun x => extraLogLoss (P.rnDeriv μ x) (s x)) P)
    (he : (∫ x, extraLogLoss (P.rnDeriv μ x) (s x) ∂P) < δ)
    (hr : (∫⁻ x, s x / Q.rnDeriv μ x ∂P) ≤ ENNReal.ofReal (1+δ)) :
    kl P Q < ENNReal.ofReal (δ+δ) := by
  let f := fun x => s x / Q.rnDeriv μ x
  have hf : Measurable f := hm.div (Measure.measurable_rnDeriv _ _)
  have hfin : (∫⁻ x, f x ∂P) ≠ ∞ := (hr.trans_lt ENNReal.ofReal_lt_top).ne
  have hu : ∀ᵐ x ∂P, 0 < Q.rnDeriv μ x := by
    filter_upwards [hs,ae_lt_top hf hfin] with x hx hy
    apply pos_iff_ne_zero.mpr
    intro hz
    unfold f at hy
    rw [hz,ENNReal.div_zero hx.1.ne'] at hy
    exact lt_irrefl _ hy
  have hd : P ≪ Q := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hq]
    apply Measure.ae_le_iff_absolutelyContinuous.mp
    intro A hA
    have hv := (ae_withDensity_iff (p := fun x => x ∈ A)
      (Measure.measurable_rnDeriv Q μ)).mp hA
    filter_upwards [hp.ae_le hv,hu] with x hx hy using hx hy.ne'
  have hf' := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin
  have ht : FiniteKL P P := by simp [FiniteKL,kl,InformationTheory.klDiv_self]
  let b := fun x => extraLogLoss (P.rnDeriv μ x) (s x) + ((f x).toReal-1)
  have hb : Integrable b P := hi.add (hf'.sub (integrable_const _))
  have hy : ∀ᵐ x ∂P, llr P Q x ≤ llr P P x + b x := by
    filter_upwards [hd.ae_le (Measure.rnDeriv_eq_div hp hq),hs,hu,Measure.rnDeriv_pos hp,
      hp.ae_le (Measure.rnDeriv_lt_top P μ),hp.ae_le (Measure.rnDeriv_lt_top Q μ),
      Measure.rnDeriv_self P] with x hx hx' hq' hp' ht' ht'' hself
    have ha := ENNReal.toReal_pos hx'.1.ne' hx'.2.ne
    have hh := ENNReal.toReal_pos hq'.ne' ht''.ne
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha hh)
    rw [Real.log_div ha.ne' hh.ne'] at hlog
    simp only [llr_def,b,f,hx,hself,ENNReal.toReal_one,Real.log_one,zero_add,ENNReal.toReal_div]
    rw [Real.log_div (ENNReal.toReal_pos hp'.ne' ht'.ne).ne' hh.ne']
    exact le_trans (by linarith :
      Real.log (P.rnDeriv μ x).toReal - Real.log (Q.rnDeriv μ x).toReal ≤
        Real.log (P.rnDeriv μ x).toReal - Real.log (s x).toReal +
          ((s x).toReal / (Q.rnDeriv μ x).toReal - 1)) (add_le_add (le_max_left _ _) le_rfl)
  obtain ⟨hk,ht'⟩ := kl_le_of_excess ht hd hb hy
  have hi' : (∫ x, (f x).toReal ∂P) ≤ 1+δ := by
    rw [integral_toReal hf.aemeasurable (ae_lt_top hf hfin)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hr).trans_eq (ENNReal.toReal_ofReal (by positivity))
  unfold b at ht'
  rw [integral_add hi (show Integrable (fun x => (f x).toReal-1) P from hf'.sub (integrable_const _)),integral_sub hf' (integrable_const _),
    integral_const,probReal_univ,one_smul] at ht'
  rw [show kl P P = 0 from InformationTheory.klDiv_self P,ENNReal.toReal_zero] at ht'
  rw [← ENNReal.ofReal_toReal hk.ne,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith

end NonparametricBayes
