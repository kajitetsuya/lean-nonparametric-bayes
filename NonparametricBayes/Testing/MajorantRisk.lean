/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.RiskWitness
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Separation for integrable differences with one-sided bounds
GV (2017), Proposition D.1, pp. 533–534. No common bound is needed
on the negative parts of the alternatives.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : Set (X → ℝ)}

/-- Square-integrable majorants of at least one member of the family. -/
def majorants (μ : Measure X) (F : Set (X → ℝ)) : Set (Lp ℝ 2 μ) :=
  {u | ∃ f ∈ F, ∀ᵐ x ∂μ, f x ≤ u x}

theorem majorants_convex (μ : Measure X) (hf : Convex ℝ F) :
    Convex ℝ (majorants μ F) := by
  rintro u ⟨f,hf',hu⟩ v ⟨g,hg,hv⟩ a b ha hb he
  refine ⟨_,hf hf' hg ha hb he,?_⟩
  filter_upwards [hu,hv,Lp.coeFn_add (a • u) (b • v),Lp.coeFn_smul a u,
    Lp.coeFn_smul b v] with x h1 h2 h3 h4 h5
  simp only [h3,Pi.add_apply,h4,h5,Pi.smul_apply,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem tendsto_clip {g f : X → ℝ} (hg : Measurable g)
    (hu : ∀ x, g x ∈ Icc (0:ℝ) 1) (hi : Integrable f μ) :
    Tendsto (fun n : ℕ => ∫ x, g x * max (f x) (-(n:ℝ)) ∂μ)
      atTop (𝓝 (∫ x, g x * f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun n => hg.aestronglyMeasurable.mul
      (hi.aestronglyMeasurable.sup aestronglyMeasurable_const)) hi.abs ?_ ?_
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hu x).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hu x).2).trans ?_
    exact abs_le.mpr ⟨(neg_abs_le _).trans (le_max_left _ _),
      max_le (le_abs_self _) ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (abs_nonneg _))⟩
  refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-f x))]
    with n hn
  rw [max_eq_left (by linarith : -(n:ℝ) ≤ f x)]

theorem exists_majorant_risk_test {δ : ℝ} (hf : Convex ℝ F)
    (hi : ∀ f ∈ F, Integrable f μ)
    (hb : ∀ f ∈ F, ∃ B : ℝ, ∀ᵐ x ∂μ, f x ≤ B)
    (hd : ∀ f ∈ F, δ ≤ ∫ x, max (f x) 0 ∂μ) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      ∀ f ∈ F, δ ≤ ∫ x, g x * f x ∂μ := by
  have hh : ∀ u ∈ majorants μ F, δ ≤ positiveRisk u := by
    rintro u ⟨f,hf',hu⟩
    refine (hd f hf').trans (integral_mono_ae ((hi f hf').pos_part)
      ((l2_integrable u).pos_part) ?_)
    exact hu.mono fun _ hx => max_le_max hx le_rfl
  obtain ⟨g,hg,hu,hw⟩ := exists_risk_witness (majorants_convex μ hf) hh
  refine ⟨g,hg,hu,?_⟩
  intro f hf'
  obtain ⟨B,hB⟩ := hb f hf'
  refine ge_of_tendsto (tendsto_clip hg hu (hi f hf')) (Eventually.of_forall fun n => ?_)
  let w := fun x => max (f x) (-(n:ℝ))
  have hmem : MemLp w 2 μ := by
    refine memLp_of_bounded (a := -(n:ℝ)) (b := max B (-(n:ℝ))) ?_
      ((hi f hf').aestronglyMeasurable.sup aestronglyMeasurable_const) _
    exact hB.mono fun _ hx => ⟨le_max_right _ _,max_le_max hx le_rfl⟩
  have hs : hmem.toLp w ∈ majorants μ F := by
    refine ⟨f,hf',?_⟩
    filter_upwards [hmem.coeFn_toLp] with x hx
    rw [hx]
    exact le_max_left _ _
  refine (hw _ hs).trans_eq (integral_congr_ae ?_)
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx]

end NonparametricBayes
