/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.AtomicGeometry
public import NonparametricBayes.Divergence.PriorMass
public import NonparametricBayes.Posterior.Atom
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # An information-scale counterexample for the residual posterior rate
GV (2017), Theorem 8.20, p. 207, final clause. Two truth atoms have
equal mass. The third observation absorbs the candidate's remaining mass.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.ResidualExample
open NonparametricBayes.Hellinger

/-- The true law, which puts mass one half on each of the points `0` and `1`. -/
def trueLaw : Measure (Fin 3) :=
  ENNReal.ofReal (1/2) • Measure.dirac 0 + ENNReal.ofReal (1/2) • Measure.dirac 1

instance isProbabilityMeasure_trueLaw : IsProbabilityMeasure trueLaw := by
  constructor
  simp only [trueLaw,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

def info (t : ℝ≥0) : ℝ := (t:ℝ)^2 + t

def price (x : ℝ) : ℝ := Real.exp (-x) / 2

theorem price_pos (x : ℝ) : 0 < price x := by unfold price; positivity

theorem price_le {x : ℝ} (hx : 0 ≤ x) : price x ≤ 1/2 := by
  unfold price
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (by norm_num)

def alternative (t : ℝ≥0) : Measure (Fin 3) :=
  let a := price (info t+t)
  let b := price (info t-t)
  ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac 1 +
    ENNReal.ofReal (1-(a+b)) • Measure.dirac 2

instance isProbabilityMeasure_alternative (t : ℝ≥0) : IsProbabilityMeasure (alternative t) := by
  have ha : price (info t+t) ≤ 1/2 := price_le (by unfold info; positivity)
  have hb : price (info t-t) ≤ 1/2 := price_le (by unfold info; nlinarith)
  have hn := (price_pos (info t+t)).le
  have hm := (price_pos (info t-t)).le
  constructor
  simp only [alternative,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add hn hm,← ENNReal.ofReal_add (add_nonneg hn hm) (by linarith),
    add_sub_cancel,ENNReal.ofReal_one]

theorem alternative_zero (t : ℝ≥0) : alternative t {0} = ENNReal.ofReal (price (info t+t)) := by
  norm_num [alternative,Measure.dirac_apply]

theorem alternative_one (t : ℝ≥0) : alternative t {1} = ENNReal.ofReal (price (info t-t)) := by
  norm_num [alternative,Measure.dirac_apply]

theorem trueLaw_zero : trueLaw {0} = ENNReal.ofReal (1/2) := by
  norm_num [trueLaw,Measure.dirac_apply]

theorem trueLaw_one : trueLaw {1} = ENNReal.ofReal (1/2) := by
  norm_num [trueLaw,Measure.dirac_apply]

theorem absolutelyContinuous_trueLaw (t : ℝ≥0) : trueLaw ≪ alternative t := by
  intro s hs
  have h0 : (0:Fin 3) ∉ s := fun h =>
    (ENNReal.ofReal_pos.mpr (price_pos _)).ne' ((alternative_zero t).symm.trans
      (measure_mono_null (singleton_subset_iff.mpr h) hs))
  have h1 : (1:Fin 3) ∉ s := fun h =>
    (ENNReal.ofReal_pos.mpr (price_pos _)).ne' ((alternative_one t).symm.trans
      (measure_mono_null (singleton_subset_iff.mpr h) hs))
  simp [trueLaw,h0,h1]

theorem llr_trueLaw_eq (t : ℝ≥0) {i : Fin 3} {u : ℝ} (hp : trueLaw {i} = ENNReal.ofReal (1/2))
    (hq : alternative t {i} = ENNReal.ofReal (price u)) :
    llr trueLaw (alternative t) i = u := by
  have h0 : alternative t {i} ≠ 0 := hq.trans_ne (ENNReal.ofReal_pos.mpr (price_pos _)).ne'
  unfold llr
  rw [rnDeriv_at_atom_eq (absolutelyContinuous_trueLaw t) h0 (measure_ne_top _ _),hp,hq,
      ENNReal.toReal_div,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),ENNReal.toReal_ofReal (price_pos u).le,
    price,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0), one_div,Real.log_inv,Real.log_exp,
    neg_neg]

theorem exists_toReal_kl_eq_info (t : ℝ≥0) :
    ∃ h : FiniteKL trueLaw (alternative t), (kl trueLaw (alternative t)).toReal = info t ∧
      centeredLogMoment trueLaw (alternative t) 2 h = ENNReal.ofReal ((t:ℝ)^2) := by
  have hi : Integrable (llr trueLaw (alternative t)) trueLaw := by
    unfold trueLaw
    exact ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
  have hf : FiniteKL trueLaw (alternative t) :=
    lt_top_iff_ne_top.mpr
      (InformationTheory.klDiv_ne_top_iff.mpr ⟨absolutelyContinuous_trueLaw t,hi⟩)
  have h0 := llr_trueLaw_eq t trueLaw_zero (alternative_zero t)
  have h1 := llr_trueLaw_eq t trueLaw_one (alternative_one t)
  have hk : (kl trueLaw (alternative t)).toReal = info t := by
    rw [kl_toReal_eq_integral_llr _ _ hf]
    generalize llr trueLaw (alternative t) = f at h0 h1 ⊢
    rw [trueLaw,
        integral_add_measure ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
      integral_smul_measure,integral_dirac,integral_dirac,smul_eq_mul,smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2),h0,h1]
    ring
  refine ⟨hf,hk,?_⟩
  simp only [centeredLogMoment,hk,Real.rpow_two,sq_abs]
  generalize llr trueLaw (alternative t) = f at h0 h1 ⊢
  rw [trueLaw,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac,lintegral_dirac,h0,h1,smul_eq_mul,smul_eq_mul]
  rw [show info t + t - info t = (t:ℝ) by ring,show info t - t - info t = -(t:ℝ) by ring,
    neg_sq,← add_mul,← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

end NonparametricBayes.ResidualExample
