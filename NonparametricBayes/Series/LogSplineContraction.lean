/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SplineLogNorm
public import NonparametricBayes.Series.SplineRate
public import NonparametricBayes.Series.HolderLog
public import NonparametricBayes.Series.HolderTaylor

/-! # Posterior contraction for clamped log splines
GV (2017), Theorem 9.1, pp. 234–236 and Definition C.4, p. 530.
For every positive smoothness α=m+β up to the order r+1,
including β=1, all posterior versions contract at the balanced
power rate. The true density need not lie in any spline space.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem HolderTower.log_approximation {P : Measure ℝ} {p : ℝ → ℝ} {m : ℕ} {β L : ℝ}
    (hm : Measurable p) (h : HolderTower m β p) (hβ : β ∈ Ioc (0:ℝ) 1)
    (hl : 0 ≤ L) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < p x ∧ |Real.log (p x)| ≤ L)
    (he : P = unitBase.withDensity (fun x => ENNReal.ofReal (p x))) :
    BoundedTilt unitBase P (fun x => Real.log (p x)) L ∧
      ∃ A : ℝ, 0 ≤ A ∧ PolynomialError (Ico 0 1) (fun x => Real.log (p x)) m (m+β) A := by
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : exp (-L) ≤ p x :=
    (le_log_iff_exp_le (hp x hx).1).mp (abs_le.mp (hp x hx).2).1
  obtain ⟨A,ha,ht⟩ := (h.log hβ.2 (exp_pos _) hb).exists_polynomialError_Icc_zero hβ.1
  have hs : ∀ᵐ x ∂unitBase, x ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ico).mono fun _ hx => Ico_subset_Icc_self hx
  refine ⟨⟨hm.log,hs.mono fun x hx => (hp x hx).2,0,by simpa using hl,?_⟩,
    A,ha,ht.mono Ico_subset_Icc_self⟩
  rw [he]
  apply withDensity_congr_ae
  filter_upwards [hs] with x hx
  rw [sub_zero,exp_log (hp x hx).1]

theorem contracts_log_splines (r : ℕ) (N : ℕ → ℕ) [∀ n, NeZero (N n)]
    [∀ n, MeasurableSpace (centeredSpace (Fin (N n+r)))]
    [∀ n, BorelSpace (centeredSpace (Fin (N n+r)))]
    {P : Measure ℝ} [IsProbabilityMeasure P]
    {prior : ∀ n, Measure (centeredSpace (Fin (N n+r)))} [∀ n, IsProbabilityMeasure (prior n)]
    {K : ∀ n, Kernel (centeredSpace (Fin (N n+r))) (Fin n → ℝ)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n, Kernel (Fin n → ℝ) (centeredSpace (Fin (N n+r)))} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior (prior n) (K n) (R n))
    {m : ℕ} {β M C c T : ℝ} (hβ : β ∈ Ioc (0:ℝ) 1) (hq : m+β ≤ (r+1:ℝ))
    (hM : 0 ≤ M) (hc : 0 ≤ C) (hc' : 0 < c) (ht : 0 ≤ T)
    {p : ℝ → ℝ} (hm : Measurable p) (hs : HolderTower m β p)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < p x ∧ |Real.log (p x)| ≤ splineLogConstant r*M/2)
    (he : P = unitBase.withDensity (fun x => ENNReal.ofReal (p x)))
    (h : ∀ᶠ n in atTop,
      FlatSeriesPrior (prior n) M C ∧
      (∀ u ∈ seriesBox (Fin (N n+r)) M,
        K n u = sampleLaw (exponentialLaw unitBase (centeredSeries (splineBasis (N n) r) u)) n) ∧
      ((N n+r:ℕ) : ℝ) ∈ Icc (c*(n:ℝ)^(1/(2*(m+β)+1):ℝ)) (T*(n:ℝ)^(1/(2*(m+β)+1):ℝ))) :
    Contracts atTop (fun n => sampleLaw P n) R
      (fun n u => ENNReal.ofReal √(hellingerSq P (exponentialLaw unitBase
        (centeredSeries (splineBasis (N n) r) u))).toReal)
      (fun n => ENNReal.ofReal (sobolevRate (m+β) n)) := by
  obtain ⟨g,hv,hg⟩ := splineDualBound_spec r
  have hv' := splineDualBound_pos r
  have hd := splineLogConstant_pos r
  have hl : 0 ≤ splineLogConstant r*M/2 := by positivity
  obtain ⟨hf,A,ha,he'⟩ := hs.log_approximation hm hβ hl hp he
  have hmr : m ≤ r := by
    have hh : (m:ℝ) < r+1 := by linarith [hβ.1]
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  have hsm : splineDualBound r*(splineLogConstant r*M/2) ≤ M/2 := by
    rw [splineLogConstant,show splineDualBound r*(1/(2*splineDualBound r)*M/2) = M/4 by
      field_simp; ring]
    linarith
  exact hg.contracts hv N hR (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) hβ.1)
    hl hc ha hc' ht hsm hf hmr he' h

end NonparametricBayes
