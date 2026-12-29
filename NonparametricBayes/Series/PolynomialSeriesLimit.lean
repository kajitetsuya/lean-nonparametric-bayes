/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.PowerSeriesRow

/-! # Adaptive contraction by finite random series
GV (2017), Theorem 10.21, p. 291. Use polynomial numerical
conditions at the selected dimensions. The expected posterior mass
conclusion holds for general observation experiments, arbitrary
diverging multipliers, and every supplied posterior version.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

theorem finiteSeries_contraction {X Θ : ℕ → Type*} {V : Type*} {q : ℕ}
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, MeasurableSpace.CountableOrCountablyGenerated (Θ n) (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {K : ∀ n, Kernel (Θ n) (X n)} [∀ n, IsMarkovKernel (K n)]
    {prior : ∀ n, Measure (Θ n)} [∀ n, IsProbabilityMeasure (prior n)]
    {R : ∀ n, Kernel (X n) (Θ n)} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (K n) (R n))
    {d : ∀ n, Θ n → ℝ} (hd : ∀ n, Measurable (d n))
    {S : ∀ n, Set (Θ n)} (hs : ∀ n, MeasurableSet (S n))
    {ε r b : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < ε n ∧ ε n ≤ r n)
    (ht : Tendsto (fun n : ℕ => n*(ε n)^2) atTop atTop)
    (hr' : Tendsto r atTop (𝓝 0)) (hb : Tendsto b atTop atTop)
    {k a c A L C B ξ κ : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hL : 0 < L) (hC : 0 ≤ C) (hξ : 0 < ξ) (hκ : 0 < κ)
    (h : ∀ᶠ n in atTop, PolynomialSeries V q n (P n) (K n) (prior n) (S n) (d n)
      (ε n) (r n) (b n) k a c A L C B ξ κ)
    (M : ℕ → ℝ) (hm : Tendsto M atTop atTop) :
    Tendsto (fun n => ∫⁻ x, R n x {θ | M n*r n < d n θ} ∂P n) atTop (𝓝 0) := by
  let D := max 1 (max (5*C) ((A+C*(k+1/2+1))*B+1))
  let F := max D (entropyFactor q k ((c+2)/a) B)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hF : 0 < F := hD.trans_le (le_max_left _ _)
  have ht' := ht.const_mul_atTop hD
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hξ
  refine finite_series_contraction (V := fun _ => V) (Z := fun _ => Fin q → ℝ)
    (r := r) (v := fun n => F*(n*(r n)^2)) (c := κ/(6*F)) hR hd hs (by positivity)
    (hr.mono fun _ hi => hi.1.trans_le hi.2) ht'
    (tendsto_leakFactor hb hL hD) ?_ ?_ M hm
  · filter_upwards [hr] with n hnr
    exact mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hnr.1.le hnr.2 2) (Nat.cast_nonneg _)) (by positivity) hF.le
  filter_upwards [h,hr,hr'.eventually (gt_mem_nhds zero_lt_one),
    hb.eventually (eventually_ge_atTop 0),ht.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_gt_atTop (2*C)),eventually_gt_atTop (0:ℕ)]
    with n hi hnr hu hbn hv hN hn'
  exact hi.seriesRow_budget hn' hnr.1 hnr.2 (le_of_lt hu) hbn hv hk ha hc hA hL hC hξ hD hF
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _) hN

end NonparametricBayes
