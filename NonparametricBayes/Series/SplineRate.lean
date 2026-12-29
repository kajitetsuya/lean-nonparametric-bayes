/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SplineApproximation
public import NonparametricBayes.Series.ProjectionRate

/-! # Rates from local polynomial error
GV (2017), Theorem 9.1, pp. 234–236. The approximation input
is a property of the log density. All spline assumptions are
discharged uniformly over meshes at fixed degree.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem IsCellDualTable.contracts {r m : ℕ} {V : ℝ}
    {g : (Fin r → Fin (2*r+1)) → ℝ → ℝ} (hg : IsCellDualTable r g V) (hv : 1 ≤ V)
    (N : ℕ → ℕ) [∀ n, NeZero (N n)]
    [∀ n, MeasurableSpace (centeredSpace (Fin (N n+r)))]
    [∀ n, BorelSpace (centeredSpace (Fin (N n+r)))]
    {P : Measure ℝ} [IsProbabilityMeasure P]
    {prior : ∀ n, Measure (centeredSpace (Fin (N n+r)))} [∀ n, IsProbabilityMeasure (prior n)]
    {K : ∀ n, Kernel (centeredSpace (Fin (N n+r))) (Fin n → ℝ)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin n → ℝ) (centeredSpace (Fin (N n+r)))} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (K n) (R n))
    {α L M C A c T : ℝ} (ha : 0 < α) (hl : 0 ≤ L) (hc : 0 ≤ C)
    (hA : 0 ≤ A) (hc' : 0 < c) (ht : 0 ≤ T) (hsmall : V*L ≤ M/2)
    {f : ℝ → ℝ} (hp : BoundedTilt unitBase P f L)
    (hm : m ≤ r) (hf : PolynomialError (Ico 0 1) f m α A)
    (h : ∀ᶠ n in atTop,
      FlatSeriesPrior (prior n) M C ∧
      (∀ u ∈ seriesBox (Fin (N n+r)) M,
        K n u = sampleLaw (exponentialLaw unitBase (centeredSeries (splineBasis (N n) r) u)) n) ∧
      ((N n+r:ℕ) : ℝ) ∈ Icc (c*(n:ℝ)^(1/(2*α+1):ℝ)) (T*(n:ℝ)^(1/(2*α+1):ℝ))) :
    Contracts atTop (fun n => sampleLaw P n) R
      (fun n u => ENNReal.ofReal √(hellingerSq P (exponentialLaw unitBase
        (centeredSeries (splineBasis (N n) r) u))).toReal)
      (fun n => ENNReal.ofReal (sobolevRate α n)) := by
  have hμ := isProbabilityMeasure_unitBase
  have hv' := zero_lt_one.trans_le hv
  let hne : ∀ n, Nonempty (Fin (N n+r)) := fun n =>
    ⟨⟨0,Nat.add_pos_left (NeZero.pos (N n)) r⟩⟩
  refine contracts_local_series (I := fun n => Fin (N n+r)) hR
    (fun n => splineBasis (N n) r) (fun n => unityBasis_unitBase (N n) r)
    ha hl hc (splineConstant_pos r V) (show 0 ≤ A*((r+1:ℝ)^2)^α by positivity)
    hc' ht hv'.le hsmall hp ?_
  filter_upwards [h] with n hn
  refine ⟨hn.1,hn.2.1,?_,fun i => integral_unitBase_le_splineConstant i V,splineDual (N n) r g,
    (r+1:ℝ)*(N n*V),by positivity,add_one_mul_le_splineConstant (N n) r V,hg.dualBasis_unitBase
                         (N n),
    hg.localizedFamily_unitBase hv'.le (N n),hf.localFit_unitBase (N n) r hm ha hA g⟩
  simpa only [Fintype.card_fin] using hn.2.2

end NonparametricBayes
