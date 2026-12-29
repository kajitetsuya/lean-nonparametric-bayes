/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.EnvelopeLaw

/-! # The unconditional cost of changing both centers
GV (2017), Theorem 12.2. The expected envelope charge does not use
independence between observations. A later joint-gap transfer of
bootstrap limits may use it; that mode is not formalized here.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open scoped Topology

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P : Measure X} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → X} {G : X → ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem expected_empirical (hme : ∀ i, MeasurePreserving (Z i) μ P)
    (hg : Measurable G) (hi : Integrable G P) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => empirical G (row Z n ω)) μ ∧
    (∫ ω, empirical G (row Z n ω) ∂μ) = ∫ z, G z ∂P := by
  have hh (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (fun ω => G (Z i ω)) μ :=
    (hme i).integrable_comp_of_integrable hi
  have he (i) : (∫ ω, G (Z i ω) ∂μ) = ∫ z, G z ∂P := by
    rw [← integral_map (hme i).measurable.aemeasurable hg.aestronglyMeasurable,(hme i).map_eq]
  refine ⟨(integrable_finsetSum _ hh).const_mul _,?_⟩
  unfold empirical row
  rw [integral_const_mul,integral_finsetSum _ hh]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (by positivity),one_mul]

omit [IsProbabilityMeasure P] in
theorem tendsto_integral_penalty (α : Measure X) (D : Measure (ProbabilityMeasure X))
    (hme : ∀ i, MeasurePreserving (Z i) μ P) (hg : Measurable G) (hi : Integrable G P) :
    Tendsto (fun n => ∫ ω, penalty α D G (row Z n ω) ∂μ) atTop (𝓝 0) := by
  have ht := (tendsto_beta_perturbation_const (a := α.real univ) measureReal_nonneg
    (show (0:ℝ) ≤ 1 by norm_num)).mul_const (center D G + ∫ z, G z ∂P)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨hk,he⟩ := expected_empirical hme hg hi hn
  unfold penalty charge allowance
  rw [integral_const_mul,integral_mul_const,integral_add (integrable_const _) hk,he,
    integral_const,probReal_univ (μ := μ),one_smul]
  ring

end NonparametricBayes.BridgeLimit
