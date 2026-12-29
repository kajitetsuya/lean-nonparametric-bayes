/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Posterior.RandomCharge
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Kernel.Disintegration.CDFToKernel

/-! # One common event of CDF regularity
GV (2017), Theorem 3.1, pp. 27–28. Only countably many continuity
statements are used after pushing the process to a real coordinate.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace NonparametricBayes
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure Ω} {μ : Measure X} {Z : Set X → Ω → ℝ} {e : X → ℝ}

def rationalTrace (Z : Set X → Ω → ℝ) (e : X → ℝ) (ω : Ω) (q : ℚ) :=
  Z (e ⁻¹' Iic (q:ℝ)) ω

theorem measurable_rationalTrace (h : IsRandomCharge π Z μ) (he : Measurable e) :
    Measurable (rationalTrace Z e) :=
  measurable_pi_iff.mpr fun q => h.measurable (e ⁻¹' Iic (q:ℝ)) (he measurableSet_Iic)

theorem IsRandomCharge.trace_mono (h : IsRandomCharge π Z μ) (he : Measurable e) :
    ∀ᵐ ω ∂π, Monotone (rationalTrace Z e ω) := by
  have hh : ∀ᵐ ω ∂π, ∀ a b : ℚ, a ≤ b → rationalTrace Z e ω a ≤ rationalTrace Z e ω b := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ae_all_iff.mpr fun hab => ?_
    exact h.mono (he measurableSet_Iic) (he measurableSet_Iic)
      (preimage_mono (Iic_subset_Iic.mpr (Rat.cast_le.mpr hab)))
  exact hh.mono fun _ hw _ _ hab => hw _ _ hab

variable [IsFiniteMeasure π] [IsFiniteMeasure μ]

theorem IsRandomCharge.ae_tendsto_trace_top (h : IsRandomCharge π Z μ) (he : Measurable e) :
    ∀ᵐ ω ∂π, Tendsto (rationalTrace Z e ω) atTop (𝓝 1) := by
  let s := fun n : ℕ => e ⁻¹' Iic (n:ℝ)
  have hu : ⋃ n, s n = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt (e x)
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have hl := h.ae_tendsto_from_below (s := s) (fun _ => he measurableSet_Iic)
    (fun _ _ hij => preimage_mono (Iic_subset_Iic.mpr (by exact_mod_cast hij)))
  rw [hu] at hl
  filter_upwards [hl,h.full,h.trace_mono he] with ω hw hf hm
  rw [hf] at hw
  rw [tendsto_iff_tendsto_subseq_of_monotone hm tendsto_natCast_atTop_atTop]
  simpa [rationalTrace,s,Function.comp_def] using hw

theorem IsRandomCharge.ae_tendsto_trace_bot (h : IsRandomCharge π Z μ) (he : Measurable e) :
    ∀ᵐ ω ∂π, Tendsto (rationalTrace Z e ω) atBot (𝓝 0) := by
  let s := fun n : ℕ => e ⁻¹' Iic (-(n:ℝ))
  have hu : ⋂ n, s n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (-e x)
    have hh : e x ≤ -(n:ℝ) := mem_iInter.mp hx n
    linarith
  have hl := h.ae_tendsto_from_above (s := s) (fun _ => he measurableSet_Iic)
    (fun _ _ hij => preimage_mono (Iic_subset_Iic.mpr (neg_le_neg (by exact_mod_cast hij))))
  rw [hu] at hl
  filter_upwards [hl,h.empty,h.trace_mono he] with ω hw hf hm
  rw [hf] at hw
  refine tendsto_comp_neg_atTop_iff.mp ?_
  have ha : Antitone (fun q : ℚ => rationalTrace Z e ω (-q)) :=
    hm.comp_antitone monotone_id.neg
  apply (tendsto_iff_tendsto_subseq_of_antitone ha tendsto_natCast_atTop_atTop).mpr
  simpa [rationalTrace,s,Function.comp_def] using hw

theorem IsRandomCharge.ae_iInf_rationalTrace_eq_rationalTrace (h : IsRandomCharge π Z μ)
    (he : Measurable e) (q : ℚ) :
    ∀ᵐ ω ∂π, ⨅ r : Ioi q, rationalTrace Z e ω r = rationalTrace Z e ω q := by
  let a := fun n : ℕ => q + 1 / ((n:ℚ)+1)
  have ha (n : ℕ) : q < a n := lt_add_of_pos_right _ (by positivity)
  have hm : Antitone a := by
    intro i j hij
    unfold a
    gcongr
  let s := fun n : ℕ => e ⁻¹' Iic (a n : ℝ)
  have ht : Tendsto (fun n => (a n:ℝ)) atTop (𝓝 (q:ℝ)) := by
    simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (q:ℝ)
  have hu : ⋂ n, s n = e ⁻¹' Iic (q:ℝ) := by
    ext x
    simp only [s,mem_iInter,mem_preimage,mem_Iic]
    exact ⟨fun h' => ge_of_tendsto' ht h',fun h' n => h'.trans (Rat.cast_le.mpr (ha n).le)⟩
  have hl := h.ae_tendsto_from_above (s := s) (fun _ => he measurableSet_Iic)
    (fun _ _ hij => preimage_mono (Iic_subset_Iic.mpr (Rat.cast_le.mpr (hm hij))))
  rw [hu] at hl
  filter_upwards [hl,h.trace_mono he] with ω hw hm'
  have hb : BddBelow (range fun r : Ioi q => rationalTrace Z e ω r) :=
    ⟨rationalTrace Z e ω q,by rintro _ ⟨r,rfl⟩; exact hm' r.property.le⟩
  apply le_antisymm
  · exact ge_of_tendsto' hw fun n => ciInf_le hb (⟨a n,ha n⟩ : Ioi q)
  · exact le_ciInf fun r => hm' r.property.le

theorem IsRandomCharge.ae_isRatStieltjesPoint_rationalTrace (h : IsRandomCharge π Z μ)
    (he : Measurable e) :
    ∀ᵐ ω ∂π, IsRatStieltjesPoint (rationalTrace Z e) ω := by
  filter_upwards [h.trace_mono he,h.ae_tendsto_trace_top he,h.ae_tendsto_trace_bot he,
    ae_all_iff.mpr (h.ae_iInf_rationalTrace_eq_rationalTrace he)] with ω hm ht hb hr
  exact ⟨hm,ht,hb,hr⟩

end NonparametricBayes
