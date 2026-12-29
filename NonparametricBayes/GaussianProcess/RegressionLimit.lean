/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RegressionBudget

/-! # Fixed multipliers with unknown scale and varying Gaussian laws
GV (2017), Theorem 11.23, p. 323. A sufficient correction charges
the scale resolution to the information budget. The signal space,
prior, fitted-value realization, and truth may vary by row.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Metric Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

theorem tendsto_resolution_information {r : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hl : ∀ᶠ n in atTop, -log (r n) ≤ L*(n*(r n)^2)) :
    Tendsto (fun n : ℕ => (n:ℝ)*(r n)^2) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  let a := exp (-(L*B))
  have ha : 0 < a := exp_pos _
  have he : Tendsto (fun n : ℕ => (n:ℝ)*a^2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos ha)
  filter_upwards [hr,hl,he.eventually (eventually_ge_atTop B)] with n hn hi hu
  by_contra! hx
  have hh : a ≤ r n := (le_log_iff_exp_le hn).mp
    (by linarith [mul_le_mul_of_nonneg_left hx.le hL])
  exact hx.not_ge (hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hh 2)
    (Nat.cast_nonneg n)))

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    [∀ n, CompleteSpace (E n)] [∀ n, SecondCountableTopology (E n)]
    {μ : ∀ n, Measure (E n)} [∀ n, IsGaussian (μ n)]
    {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)]
    {K : ∀ n, Kernel (E n × ℝ) (Fin n → ℝ)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin n → ℝ) (E n × ℝ)} [∀ n, IsMarkovKernel (R n)]
    {q : ∀ n, E n → Fin n → ℝ} {w : ∀ n, E n}
    {s r : ℕ → ℝ} {a b L p c D : ℝ}

theorem rejects_gaussian_regression
    (hR : ∀ n, IsPosterior ((μ n).prod (ν n)) (K n) (R n))
    (hc : ∀ n, (∫ y, y ∂μ n) = 0) (hw : ∀ n, w n ∈ (μ n).support)
    (ha : 0 < a) (hs : ∀ n, s n ∈ Icc a b) (hν : ∀ n, ν n (Icc a b)ᶜ = 0)
    (hq : ∀ᶠ n in atTop, ∀ x y, designSum (q n x) (q n y) = n*(dist x y)^2)
    (hk : ∀ n, ∀ x : E n × ℝ, x.2 ∈ Icc a b → K n x = fixedRegressionLaw (q n x.1) x.2)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ 1)
    (hφ : ∀ᶠ n in atTop, gaussianConcentration (μ n) (w n) (r n) ≤ n*(r n)^2)
    (hL : 0 ≤ L) (hl : ∀ᶠ n in atTop, -log (r n) ≤ L*(n*(r n)^2))
    (hc' : 0 < c) (hp : 0 ≤ p)
    (hm : ∀ᶠ n in atTop, ENNReal.ofReal (c*(r n)^p) ≤ ν n (Icc a b ∩ ball (s n) (r n)))
    (hD : RegressionCosts a b L p D) :
    Rejects atTop (fun n => fixedRegressionLaw (q n (w n)) (s n)) R
      (fun n => {x | 64*b*√D*r n < dist (w n) x.1 + |s n-x.2|}) ∧
    ∀ δ : ℕ → ℝ, (∀ᶠ n in atTop, 0 < δ n) →
      (∀ᶠ n in atTop, 4*D*(n*(r n)^2) ≤ gaussianConcentration (μ n) (w n) (δ n)) →
      ∀ m : ℝ, m < 1 →
        Rejects atTop (fun n => fixedRegressionLaw (q n (w n)) (s n)) R
          (fun n => {x | dist (w n) x.1 ≤ m*δ n}) := by
  have ht := tendsto_resolution_information hL (hr.mono fun _ h => h.1) hl
  have hu := ht.const_mul_atTop hD.positive
  have ht' := ht.eventually (eventually_gt_atTop 0)
  have hv := ht.eventually (eventually_ge_atTop (-log c))
  constructor
  · refine rejects_of_mean (fun n => measurableSet_lt measurable_const (by fun_prop))
      (tendsto_quadratic hu ?_)
    filter_upwards [hq,hr,hφ,hl,hm,ht',hv,ht.eventually (eventually_ge_atTop (log (2*b+1)))]
      with n hq' hr' hφ' hl' hm' hn hv' hb
    exact (hR n).regression_budget_le (hc n) (hw n) ha (hs n) (hν n) hq' (hk n)
      hD hr'.1 hr'.2 hn hφ' hc' hp hl' hv' hb hm'
  intro δ hδ hψ m hₘ
  have hh : Rejects atTop (fun n => fixedRegressionLaw (q n (w n)) (s n)) R
      (fun n => ball (w n) (δ n) ×ˢ univ) := by
    refine rejects_of_mean (fun _ => measurableSet_ball.prod MeasurableSet.univ)
      (tendsto_quadratic hu ?_)
    filter_upwards [hq,hr,hφ,hl,hm,ht',hv,hδ,hψ] with n hq' hr' hφ' hl' hm' hn hv' hd hψ'
    exact (hR n).le_regression_budget (hc n) (hw n) ha (hs n) hq' (hk n)
      hD hr'.1 hn hφ' hc' hp hl' hv' hm' hd hψ'
  apply hh.mono
  filter_upwards [hδ] with n hn
  intro x hx
  exact ⟨mem_ball.mpr ((dist_comm _ _).trans_lt
    (lt_of_le_of_lt hx (mul_lt_of_lt_one_left hn hₘ))),mem_univ _⟩

omit [∀ n, IsProbabilityMeasure (ν n)] in
/-- A lower density bound on the scale interval supplies the
polynomial witness in the preceding theorem, endpoints included. -/
theorem eventually_regression_scale_input_le (hs : ∀ n, s n ∈ Icc a b) (hab : a < b)
    (hc : 0 < c) (h : ∀ n, ENNReal.ofReal c • volume.restrict (Icc a b) ≤ ν n)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hz : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ENNReal.ofReal (c/2*(r n)^(1:ℝ)) ≤ ν n (Icc a b ∩ ball (s n) (r n)) := by
  filter_upwards [hr,hz.eventually (gt_mem_nhds (sub_pos.mpr hab))] with n hn he
  rw [rpow_one]
  exact scale_thickness_le (hs n) hc (h n) hn he.le

end NonparametricBayes
