/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.UniformGrid
public import NonparametricBayes.Series.HistogramRate

/-! # Log-spline contraction on the unit interval, order one
GV (2017), Theorem 9.1, pp. 233–234. Direct Hölder control of
the true log density suffices, including below smoothness 1/2.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem contracts_uniform_log_histograms (J : ℕ → ℕ) [∀ n, NeZero (J n)]
    [∀ n, MeasurableSpace (centeredSpace (Fin (J n)))]
    [∀ n, BorelSpace (centeredSpace (Fin (J n)))]
    {P : Measure ℝ} [IsProbabilityMeasure P]
    {prior : ∀ n, Measure (centeredSpace (Fin (J n)))} [∀ n, IsProbabilityMeasure (prior n)]
    {K : ∀ n, Kernel (centeredSpace (Fin (J n))) (Fin n → ℝ)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin n → ℝ) (centeredSpace (Fin (J n)))} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (K n) (R n))
    {α M C A c T : ℝ} (ha : 0 < α) (hm : 0 ≤ M) (hc : 0 ≤ C)
    (hA : 0 ≤ A) (hc' : 0 < c) (ht : 0 ≤ T)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hp : P = unitBase.withDensity (fun x => ENNReal.ofReal (exp (f x))))
    (hb : ∀ x ∈ Ico (0:ℝ) 1, |f x| ≤ M/2)
    (hα : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, |f y-f x| ≤ A*|y-x|^α)
    (h : ∀ᶠ n in atTop,
      FlatSeriesPrior (prior n) M C ∧
      (∀ u ∈ seriesBox (Fin (J n)) M,
        K n u = sampleLaw (exponentialLaw unitBase (centeredSeries (cellBasis gridBin) u)) n) ∧
      (J n : ℝ) ∈ Icc (c*(n:ℝ)^(1/(2*α+1):ℝ)) (T*(n:ℝ)^(1/(2*α+1):ℝ))) :
    Contracts atTop (fun n => sampleLaw P n) R
      (fun _ u => ENNReal.ofReal √(hellingerSq P (exponentialLaw unitBase
        (centeredSeries (cellBasis gridBin) u))).toReal)
      (fun n => ENNReal.ofReal (sobolevRate α n)) := by
  have hμ := isProbabilityMeasure_unitBase
  have hf' : BoundedTilt unitBase P f (M/2) := by
    refine ⟨hf,?_,0,by rw [abs_zero]; positivity,by simpa using hp⟩
    exact (ae_restrict_mem measurableSet_Ico).mono hb
  refine contracts_log_histograms (I := fun n => Fin (J n)) hR
    (fun _ => gridBin) ha (by positivity : 0 ≤ M/2) hc zero_lt_one hA hc' ht le_rfl
    hf' (fun n => balancedCells_unitBase (J n)) ?_
  filter_upwards [h] with n hn
  refine ⟨hn.1,hn.2.1,?_,?_⟩
  · simpa only [Fintype.card_fin] using hn.2.2
  simpa only [Fintype.card_fin] using gridBin_oscillation_le (J := J n) ha.le hA hα

end NonparametricBayes
