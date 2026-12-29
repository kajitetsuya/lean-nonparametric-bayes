/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.CenteredSeries
public import NonparametricBayes.Series.ConvexGrowth
public import NonparametricBayes.Series.SobolevContraction

/-! # Flat priors and the series dimension
GV (2017), Theorem 9.1, p. 234. The reference measure is intrinsic
Haar measure on the sum-zero subspace. Only a bound on the density
ratio is used, so the volume normalization is immaterial.
-/
@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace NonparametricBayes

variable {I : Type*} [Fintype I] [MeasurableSpace (centeredSpace I)]
    {prior : Measure (centeredSpace I)}
    {M C T x : ℝ}

/-- The prior has a density on the coefficient box whose ratio of upper to lower bounds is at most
exponential in the dimension. -/
def FlatSeriesPrior (prior : Measure (centeredSpace I)) (M C : ℝ) : Prop :=
  ∃ (ν : Measure (centeredSpace I)) (_ : Measure.IsAddHaarMeasure ν)
      (f : centeredSpace I → ℝ≥0∞) (a b : ℝ),
    0 < a ∧ 0 ≤ b ∧ b/a ≤ exp (C*Fintype.card I) ∧
    (∀ᵐ u ∂ν.restrict (seriesBox I M), f u ∈ Icc (ENNReal.ofReal a) (ENNReal.ofReal b)) ∧
    prior = (ν.restrict (seriesBox I M)).withDensity f

theorem flatSeriesPrior_of_powers (ν : Measure (centeredSpace I)) [Measure.IsAddHaarMeasure ν]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : centeredSpace I → ℝ≥0∞}
    (h : ∀ᵐ u ∂ν.restrict (seriesBox I M),
      f u ∈ Icc (ENNReal.ofReal (a^Fintype.card I)) (ENNReal.ofReal (b^Fintype.card I))) :
    FlatSeriesPrior ((ν.restrict (seriesBox I M)).withDensity f) M |log (b/a)| := by
  refine ⟨ν,inferInstance,f,a^Fintype.card I,b^Fintype.card I,by positivity,by positivity,?_,h,rfl⟩
  rw [← div_pow,mul_comm,exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((log_le_iff_le_exp (by positivity)).mp (le_abs_self _)) _

theorem FlatSeriesPrior.budget [BorelSpace (centeredSpace I)] (h : FlatSeriesPrior prior M C) (hc : 0 ≤ C)
    (ht : (Fintype.card I : ℝ) ≤ T*x) :
    prior (seriesBox I M)ᶜ = 0 ∧
      ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧ BallGrowth prior (seriesBox I M) A d ∧
        A ≤ exp (((1+C)*T)*x) ∧ (d:ℝ) ≤ ((1+C)*T)*x := by
  obtain ⟨ν,hν,f,a,b,ha,hb,hab,hf,rfl⟩ := h
  have hx := (Nat.cast_nonneg _).trans ht
  constructor
  · exact (withDensity_absolutelyContinuous _ _) (by
      rw [Measure.restrict_apply (closed_seriesBox I M).measurableSet.compl,
        compl_inter_self,measure_empty])
  refine ⟨b/a,Module.finrank ℝ (centeredSpace I),by positivity,
    ballGrowth_of_density (convex_seriesBox I M) ha hb hf,hab.trans (exp_le_exp.mpr ?_),?_⟩
  · linarith [mul_le_mul_of_nonneg_left ht hc]
  have hd : (Module.finrank ℝ (centeredSpace I) : ℝ) ≤ Fintype.card I := by
    exact_mod_cast finrank_real_le_card I
  exact hd.trans (ht.trans (by linarith [mul_nonneg hc hx]))

theorem series_balance {α : ℝ} (ha : 0 < α) {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*sobolevRate α n^2 = (n:ℝ)^(1/(2*α+1):ℝ) ∧
    1 ≤ (n:ℝ)*sobolevRate α n^2 ∧
    ((n:ℝ)^(1/(2*α+1):ℝ))^(-α) = sobolevRate α n := by
  have hp : 0 < (n:ℝ) := by positivity
  have hd : 0 < 2*α+1 := by positivity
  have he : (n:ℝ)*sobolevRate α n^2 = (n:ℝ)^(1/(2*α+1):ℝ) := by
    rw [sobolevRate,← rpow_mul_natCast hp.le]
    conv_lhs => lhs;rw [← rpow_one (n:ℝ)]
    rw [← rpow_add hp]
    congr 1
    push_cast
    field_simp
    ring
  refine ⟨he,?_,?_⟩
  · rw [he]
    exact one_le_rpow (by exact_mod_cast (show 1 ≤ n from hn)) (by positivity)
  rw [← rpow_mul hp.le,sobolevRate]
  congr 1
  ring

theorem series_bias_le {α c : ℝ} (ha : 0 < α) (hc : 0 < c) {n J : ℕ} (hn : 0 < n)
    (h : c*(n:ℝ)^(1/(2*α+1):ℝ) ≤ J) :
    (J:ℝ)^(-α) ≤ c^(-α)*sobolevRate α n := by
  refine (rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr ha.le)).trans_eq ?_
  rw [mul_rpow hc.le (by positivity),(series_balance ha hn).2.2]

end NonparametricBayes
