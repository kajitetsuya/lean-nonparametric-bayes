/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # A common source of randomness for converging scalar laws
Castillo (2017), Theorem 3, pp. 2080–2081. We couple the
one-dimensional laws at fixed nodes by inverse distribution
functions. The approximating distributions can have atoms.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

/-- The uniform law on the open unit interval. -/
def openUniform := (volume : Measure ℝ).restrict (Ioo 0 1)

theorem isProbabilityMeasure_openUniform : IsProbabilityMeasure openUniform :=
  ⟨by simp [openUniform,Real.volume_Ioo]⟩

def inverseCDF (P : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0:ℝ) 1 then sInf {x | u ≤ cdf P x} else 0

theorem inverseCDF_le_iff_le_cdf (P : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) :
    inverseCDF P u ≤ x ↔ u ≤ cdf P x := by
  let S := {t | u ≤ cdf P t}
  have hn : S.Nonempty := by
    obtain ⟨t,ht⟩ := ((tendsto_cdf_atTop P).eventually (lt_mem_nhds hu.2)).exists
    exact ⟨t,ht.le⟩
  have hb : BddBelow S := by
    obtain ⟨t,ht⟩ := eventually_atBot.mp
      ((tendsto_cdf_atBot P).eventually (gt_mem_nhds hu.1))
    exact ⟨t,fun y hy => le_of_not_gt fun h => (ht y h.le).not_ge hy⟩
  rw [inverseCDF,ite_eq_left hu]
  refine ⟨fun h => ?_,fun h => csInf_le hb h⟩
  rw [← (cdf P).iInf_Ioi_eq]
  refine le_ciInf fun y => ?_
  obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt hn (lt_of_le_of_lt h y.2)
  exact le_trans hz (monotone_cdf P hzy.le)

theorem measurable_inverseCDF (P : Measure ℝ) : Measurable (inverseCDF P) := by
  apply measurable_of_Iic
  intro x
  have he : inverseCDF P ⁻¹' Iic x =
      (Ioo (0:ℝ) 1 ∩ Iic (cdf P x)) ∪ ((Ioo (0:ℝ) 1)ᶜ ∩ (fun _ => (0:ℝ)) ⁻¹' Iic x) := by
    ext u
    by_cases hu : u ∈ Ioo (0:ℝ) 1
    · simp [hu,inverseCDF_le_iff_le_cdf P hu]
    simp [hu,inverseCDF]
  rw [he]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (measurable_const measurableSet_Iic))

theorem map_inverseCDF_eq (P : Measure ℝ) [IsProbabilityMeasure P] :
    openUniform.map (inverseCDF P) = P := by
  have hi := isProbabilityMeasure_openUniform
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_inverseCDF _) measurableSet_Iic,openUniform,
    Measure.restrict_apply ((measurable_inverseCDF _) measurableSet_Iic),← ofReal_cdf P]
  have hl : Ioo (0:ℝ) (cdf P x) ⊆ inverseCDF P ⁻¹' Iic x ∩ Ioo 0 1 := by
    intro u hu
    have ht : u ∈ Ioo (0:ℝ) 1 := ⟨hu.1,hu.2.trans_le (cdf_le_one P _)⟩
    exact ⟨(inverseCDF_le_iff_le_cdf P ht x).mpr hu.2.le,ht⟩
  have hh : inverseCDF P ⁻¹' Iic x ∩ Ioo 0 1 ⊆ Ioc 0 (cdf P x) :=
    fun _ hu => ⟨hu.2.1,(inverseCDF_le_iff_le_cdf P hu.2 x).mp hu.1⟩
  exact le_antisymm ((measure_mono hh).trans_eq (by rw [Real.volume_Ioc,sub_zero]))
    ((by rw [Real.volume_Ioo,sub_zero] : volume (Ioo (0:ℝ) (cdf P x)) = _).symm.trans_le
      (measure_mono hl))

theorem tendsto_inverseCDF {P : Measure ℝ} {Q : ℕ → Measure ℝ}
    (h : ∀ x, Tendsto (fun n => cdf (Q n) x) atTop (𝓝 (cdf P x)))
    (hp : StrictMono (cdf P)) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => inverseCDF (Q n) u) atTop (𝓝 (inverseCDF P u)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    have hh : cdf P a < u :=
        lt_of_not_ge fun he => ha.not_ge ((inverseCDF_le_iff_le_cdf P hu a).mpr he)
    exact ((h a).eventually (gt_mem_nhds hh)).mono fun n hn =>
      lt_of_not_ge fun he => hn.not_ge ((inverseCDF_le_iff_le_cdf (Q n) hu a).mp he)
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have hh := ((inverseCDF_le_iff_le_cdf P hu _).mp le_rfl).trans_lt (hp ha)
  exact ((h a).eventually (lt_mem_nhds hh)).mono fun n hn =>
    ((inverseCDF_le_iff_le_cdf (Q n) hu a).mpr hn.le).trans_lt hab

end NonparametricBayes
