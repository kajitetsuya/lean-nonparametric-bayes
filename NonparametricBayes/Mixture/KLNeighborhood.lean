/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.DensityExcess
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # KL upper bounds in a neighborhood
GV (2017), Theorem 7.2, p. 167. The parameter space can index
arbitrary probability laws, with no identifiability requirement.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {X : Type*} [MeasurableSpace X] {P μ : Measure X} [IsProbabilityMeasure P]
    [SigmaFinite μ]

omit [IsProbabilityMeasure P] [SigmaFinite μ] in
theorem ae_density_under_lt {Q : Measure X} [IsFiniteMeasure Q]
    {q : X → ℝ≥0∞} (hq : Measurable q) (he : Q = μ.withDensity q)
    (ha : P ≪ μ) : ∀ᵐ x ∂P, q x < ∞ := by
  have hu := measure_ne_top Q univ
  rw [he,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at hu
  exact ha.ae_le (ae_lt_top hq hu)

theorem kl_lt_near {T : Type*} {l : Filter T} [l.IsCountablyGenerated]
    {Q : T → Measure X} [∀ y, IsProbabilityMeasure (Q y)]
    {R : Measure X} [IsProbabilityMeasure R]
    {r : X → ℝ≥0∞} {q : T → X → ℝ≥0∞}
    (hm : Measurable r) (hn : ∀ y, Measurable (q y))
    (hR : R = μ.withDensity r) (hQ : ∀ y, Q y = μ.withDensity (q y))
    {ε : ℝ} (hr : kl P R < ENNReal.ofReal ε)
    {B : X → ℝ} (hB : Integrable B P)
    (hb : ∀ᶠ y in l, ∀ᵐ x ∂P, 0 < q y x ∧ extraLogLoss (r x) (q y x) ≤ B x)
    (hl : ∀ y : ℕ → T, Tendsto y atTop l →
      ∀ᵐ x ∂P, r x ≤ atTop.liminf (fun n => q (y n) x)) :
    ∀ᶠ y in l, kl P (Q y) < ENNReal.ofReal ε := by
  have hf : FiniteKL P R := hr.trans ENNReal.ofReal_lt_top
  have ha := absolutelyContinuous_finiteKL hf
  have hd : P ≪ μ := ha.trans (by rw [hR];exact withDensity_absolutelyContinuous _ _)
  have hp : ∀ᵐ x ∂P, r x ∈ Ioo (0:ℝ≥0∞) ∞ := by
    have hp' : ∀ᵐ x ∂R, r x ≠ 0 := by
      rw [hR,ae_withDensity_iff hm]
      exact .of_forall fun _ hx => hx
    filter_upwards [ha.ae_le hp',ae_density_under_lt hm hR hd] with x hx hy
      using ⟨pos_iff_ne_zero.mpr hx,hy⟩
  refine eventually_iff_seq_eventually.mpr ?_
  intro y hy
  let F := fun n x => extraLogLoss (r x) (q (y n) x)
  have hF (n) : Measurable (F n) := by unfold F extraLogLoss;fun_prop
  have hu : ∀ᶠ n in atTop, ∀ᵐ x ∂P, ‖F n x‖ ≤ B x := by
    filter_upwards [hy.eventually hb] with n hn'
    filter_upwards [hn'] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ F n x from le_max_right _ _)]
    exact hx.2
  have hv : ∀ᵐ x ∂P, ∀ n, q (y n) x < ∞ :=
    ae_all_iff.mpr fun n => ae_density_under_lt (hn _) (hQ _) hd
  have ht : ∀ᵐ x ∂P, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [hp,hv,hl y hy] with x hx hx' hh
    exact extraLogLoss_tendsto hx (.of_forall hx') hh
  have hi := tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ => 0)
    B (.of_forall fun n => (hF n).aestronglyMeasurable) hu hB ht
  rw [integral_zero] at hi
  have he : (kl P R).toReal < ε := by
    by_contra! h
    exact hr.not_ge ((ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal hf.ne))
  filter_upwards [hy.eventually hb,hu,hi.eventually (gt_mem_nhds (sub_pos.mpr he))] with n hn' hnorm hsmall
  have hI := Integrable.mono' hB (hF n).aestronglyMeasurable hnorm
  obtain ⟨hf',hg⟩ := exists_toReal_kl_le hf hm (hn _) hR (hQ _) (hn'.mono fun _ hx => hx.1) hI
  have hh : (kl P (Q (y n))).toReal < ε :=
    hg.trans_lt (by change (kl P R).toReal + (∫ x, F n x ∂P) < ε;linarith)
  exact (ENNReal.ofReal_toReal hf'.ne).symm.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt he)).mpr hh)

end NonparametricBayes
