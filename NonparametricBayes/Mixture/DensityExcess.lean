/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Consistency.Schwartz
public import NonparametricBayes.Fractional.RelativePosterior

/-! # One-sided continuity of KL from density comparisons
GV (2017), (7.2) and Theorem 7.2, pp. 166–167.
Only the positive part of the extra log loss needs a majorant.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X]
    {P Q R : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

theorem kl_le_of_excess (hr : FiniteKL P R) (hq : P ≪ Q)
    {b : X → ℝ} (hi : Integrable b P)
    (he : ∀ᵐ x ∂P, llr P Q x ≤ llr P R x + b x) :
    ∃ _ : FiniteKL P Q, (kl P Q).toReal ≤ (kl P R).toReal + ∫ x, b x ∂P := by
  have hu := finiteKL_integrable_llr hr
  have hv : Integrable (fun x => (Q.rnDeriv P x).toReal) P := Measure.integrable_toReal_rnDeriv
  have ht : Integrable (llr P Q) P := by
    refine Integrable.mono' ((hu.add hi).norm.add hv) (measurable_llr P Q).aestronglyMeasurable ?_
    filter_upwards [he,exp_neg_llr hq] with x hx hd
    have hm := Real.add_one_le_exp (-llr P Q x)
    rw [show Real.exp (-llr P Q x) = _ from hd] at hm
    simp only [Real.norm_eq_abs,Pi.add_apply]
    exact abs_le.mpr ⟨by linarith [abs_nonneg (llr P R x + b x)],
      by linarith [le_abs_self (llr P R x + b x),
        show 0 ≤ (Q.rnDeriv P x).toReal from ENNReal.toReal_nonneg]⟩
  have hf : FiniteKL P Q := lt_top_iff_ne_top.mpr (InformationTheory.klDiv_ne_top_iff.mpr ⟨hq,ht⟩)
  refine ⟨hf,?_⟩
  rw [kl_toReal_eq_integral_llr _ _ hf,kl_toReal_eq_integral_llr _ _ hr,← integral_add hu hi]
  exact integral_mono_ae ht (hu.add hi) he

def extraLogLoss (r q : ℝ≥0∞) := max (Real.log r.toReal - Real.log q.toReal) 0

theorem extraLogLoss_tendsto {r : ℝ≥0∞} (hr : r ∈ Ioo (0:ℝ≥0∞) ∞)
    {q : ℕ → ℝ≥0∞} (hq : ∀ᶠ n in atTop, q n < ∞)
    (h : r ≤ atTop.liminf q) :
    Tendsto (fun n => extraLogLoss r (q n)) atTop (𝓝 0) := by
  have hp := ENNReal.toReal_pos hr.1.ne' hr.2.ne
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => .of_forall fun _ => ha.trans_le (le_max_right _ _)
  intro a ha
  have hl : ENNReal.ofReal (Real.exp (Real.log r.toReal - a)) < r := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hr.2.ne]
    rw [ENNReal.ofReal_lt_ofReal_iff hp,← Real.lt_log_iff_exp_lt hp]
    linarith
  filter_upwards [hq,eventually_lt_of_lt_liminf (hl.trans_le h)] with n hn he
  have he' := ENNReal.toReal_strict_mono hn.ne he
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at he'
  have hh := Real.log_lt_log (Real.exp_pos _) he'
  rw [Real.log_exp] at hh
  exact max_lt (by linarith) ha

variable {μ : Measure X} [SigmaFinite μ] {r q : X → ℝ≥0∞}

theorem exists_toReal_kl_le (hr : FiniteKL P R)
    (hm : Measurable r) (hn : Measurable q) (hR : R = μ.withDensity r)
    (hQ : Q = μ.withDensity q) (hp : ∀ᵐ x ∂P, 0 < q x)
    (hi : Integrable (fun x => extraLogLoss (r x) (q x)) P) :
    ∃ _ : FiniteKL P Q, (kl P Q).toReal ≤ (kl P R).toReal +
      ∫ x, extraLogLoss (r x) (q x) ∂P := by
  have ha := absolutelyContinuous_finiteKL hr
  have hb : R ≪ μ := by rw [hR];exact withDensity_absolutelyContinuous _ _
  have hc : Q ≪ μ := by rw [hQ];exact withDensity_absolutelyContinuous _ _
  have hd := ha.trans hb
  have he : P ≪ Q := by
    rw [hQ]
    apply Measure.ae_le_iff_absolutelyContinuous.mp
    intro s hs
    have hu := (ae_withDensity_iff (p := fun x => x ∈ s) hn).mp hs
    filter_upwards [hd.ae_le hu,hp] with x hx hpx using hx hpx.ne'
  have heq : Q.rnDeriv μ =ᵐ[μ] q := by rw [hQ];exact Measure.rnDeriv_withDensity _ hn
  have her : R.rnDeriv μ =ᵐ[μ] r := by rw [hR];exact Measure.rnDeriv_withDensity _ hm
  refine kl_le_of_excess hr he hi ?_
  filter_upwards [he.ae_le (Measure.rnDeriv_eq_div hd hc),ha.ae_le (Measure.rnDeriv_eq_div hd hb),
    Measure.rnDeriv_pos hd,hd.ae_le (Measure.rnDeriv_lt_top P μ),he.ae_le (Measure.rnDeriv_pos hc),
    ha.ae_le (Measure.rnDeriv_pos hb),hd.ae_le (Measure.rnDeriv_lt_top Q μ),
    hd.ae_le (Measure.rnDeriv_lt_top R μ),hd.ae_le heq,hd.ae_le her]
    with x hx hy hp0 hp1 hq0 hr0 hq1 hr1 hq hr'
  simp only [llr_def]
  rw [hx,hy,ENNReal.toReal_div,ENNReal.toReal_div,
    Real.log_div (ENNReal.toReal_pos hp0.ne' hp1.ne).ne' (ENNReal.toReal_pos hq0.ne' hq1.ne).ne',
    Real.log_div (ENNReal.toReal_pos hp0.ne' hp1.ne).ne' (ENNReal.toReal_pos hr0.ne' hr1.ne).ne',
    hq,hr',extraLogLoss]
  linarith [le_max_left (Real.log (r x).toReal - Real.log (q x).toReal) 0]

end NonparametricBayes
