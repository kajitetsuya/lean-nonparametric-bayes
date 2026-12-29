/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.InverseExcess

/-! # KL support via reciprocal control on positive-probability events
GV (2017), Theorem 7.1, pp. 165–166. The approximating
partition can depend on the requested accuracy. The good
event does not have to have a uniform lower mass.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
open Hellinger
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {P μ : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {ν : Measure Ω} [IsFiniteMeasure ν] {K : Kernel Ω X} [IsMarkovKernel K]

theorem positive_inverse_event {Z : Ω → ℝ≥0∞}
    {E : Set Ω} (_hE : MeasurableSet E) (hp : 0 < ν E)
    {b B : ℝ≥0∞} (hb : b < B) (he : (∫⁻ u in E, Z u ∂ν) ≤ b * ν E)
    {A : Set Ω} (ha : ∀ᵐ u ∂ν, Z u < B → u ∈ A) : 0 < ν A := by
  by_contra! hz
  have ht : ∀ᵐ u ∂ν, u ∉ A := measure_eq_zero_iff_ae_notMem.mp (le_antisymm hz bot_le)
  have hh : B * ν E ≤ ∫⁻ u in E, Z u ∂ν := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae ha,ae_restrict_of_ae ht] with u hu hv
    exact le_of_not_gt (fun h => hv (hu h))
  exact hb.not_ge ((ENNReal.mul_le_mul_iff_left hp.ne' (measure_ne_top _ _)).mp (hh.trans he))

theorem support_of_inverse_event [MeasurableSpace.CountableOrCountablyGenerated Ω X]
    (hp : P ≪ μ) (hk : ∀ᵐ u ∂ν, K u ≪ μ)
    (h : ∀ δ > 0, ∃ (s : X → ℝ≥0∞) (E : Set Ω) (b : ℝ≥0∞),
      Measurable s ∧ (∀ᵐ x ∂P, s x ∈ Ioo (0:ℝ≥0∞) ∞) ∧
      Integrable (fun x => extraLogLoss (P.rnDeriv μ x) (s x)) P ∧
      (∫ x, extraLogLoss (P.rnDeriv μ x) (s x) ∂P) < δ ∧
      MeasurableSet E ∧ 0 < ν E ∧ b < ENNReal.ofReal (1+δ) ∧
      (∫⁻ u in E, ∫⁻ x, s x / (K u).rnDeriv μ x ∂P ∂ν) ≤ b * ν E) :
    HasKLSupport P K ν := by
  intro ε he
  obtain ⟨s,E,b,hm,hs,hi,hh,hE,hp',hb,hu⟩ := h (ε/2) (half_pos he)
  have ht := kernel_klDiv_measurable (Kernel.const Ω P) K
  refine ⟨{u | kl P (K u) < ENNReal.ofReal ε},measurableSet_lt ht measurable_const,
    positive_inverse_event hE hp' hb hu ?_,fun _ hx => hx⟩
  filter_upwards [hk] with u hku
  intro hx
  have hl := kl_lt_ofReal_add hp hku hm hs (half_pos he) hi hh hx.le
  rwa [add_halves] at hl

theorem path_support_of_inverse {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Countable A] [MeasurableSpace.CountableOrCountablyGenerated Ω (ℕ → A)]
    {P μ : Measure (ℕ → A)} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {K : Kernel Ω (ℕ → A)} [IsMarkovKernel K]
    (hp : FiniteKL P μ) (hk : ∀ᵐ u ∂ν, K u ≪ μ)
    {c : ℕ → ℝ≥0∞} (hc : ∀ n, c n ≠ ∞)
    (hcell : ∀ n x, c n * μ (pathCell x n) = 1)
    (h : ∀ δ > 0, ∃ᶠ n in atTop, ∃ (E : Set Ω) (b : ℝ≥0∞),
      MeasurableSet E ∧ 0 < ν E ∧ b < ENNReal.ofReal (1+δ) ∧
      (∫⁻ u in E, ∫⁻ x, c n * P (pathCell x n) / (K u).rnDeriv μ x ∂P ∂ν) ≤ b * ν E) :
    HasKLSupport P K ν := by
  refine support_of_inverse_event (absolutelyContinuous_finiteKL hp) hk ?_
  intro δ hd
  obtain ⟨n,⟨E,b,hE,hν,hb,hh⟩,hi,he⟩ :=
    ((h δ hd).and_eventually (path_projection_excess hp hc hcell hd)).exists
  have hm : Measurable (fun x => c n * P (pathCell x n)) :=
    measurable_const.mul ((cell_mass_measurable P n).mono ((pathFiltration A).le n) le_rfl)
  refine ⟨_,E,b,hm,?_,hi,he,hE,hν,hb,hh⟩
  have ht := ae_lt_top (show Measurable (fun x => (c n * P (pathCell x n))⁻¹) from hm.inv)
    ((inverse_projection_le P (hc n) (hcell n)).trans_lt ENNReal.one_lt_top).ne
  filter_upwards [ht] with x hx using
    ⟨ENNReal.inv_lt_top.mp hx, (ENNReal.mul_ne_top (hc n) (measure_ne_top _ _)).lt_top⟩

end NonparametricBayes
