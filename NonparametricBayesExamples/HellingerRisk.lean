/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Basic

/-!
# From local tests and a squared log tail to posterior risk

An application of the general results for experiments, motivated by GV (2017),
(8.3)–(8.8), pp. 197–199 and Kaji (2026), Theorem 2. The radius and the
tail budget refer to the entire experiment. The cover geometry is arbitrary.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set NonparametricBayes
open scoped ENNReal
namespace NonparametricBayes.Examples
open Hellinger

variable {Θ X I : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [Fintype I]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {π : Measure Θ} [IsProbabilityMeasure π] {P : Measure X} [IsProbabilityMeasure P]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

/-- A posterior risk bound without KL or variance assumptions. Local tests may be built
only on the part of the sieve that intersects the bad set. -/
theorem risk_of_hellinger_net (hR : IsPosterior π K R)
    {A S W : Set Θ} (hA : MeasurableSet A) (hW : MeasurableSet W)
    {d r α β h t v : ℝ≥0∞} (hd : 0 < d) (hr : 0 < r) (hm : d + r ≤ π W)
    {c u D : ℝ} (hc : 1 < c) (hD : 0 < D)
    (hh : ∀ θ ∈ W, hellingerSq P (K θ) ≤ h)
    (ht : ∀ θ ∈ W, tailLogMoment P (K θ) c 2 ≤ t)
    (hu : ENNReal.ofReal (klUpperCoeff c) * h + ENNReal.ofReal (Real.log c)⁻¹ * t <
      ENNReal.ofReal u)
    (hv : ENNReal.ofReal (variationUpperCoeff c 2) * h + t < v)
    (e : Θ → Θ → ℝ) (centers : I → Θ) (ρ : ℝ)
    (cover : ∀ θ ∈ A ∩ S, ∃ i, e θ (centers i) < ρ)
    (tri : ∀ θ ∈ A ∩ S, ∀ η ∈ A ∩ S, ∀ i, e η θ ≤ e η (centers i) + e θ (centers i))
    (tests : ∀ θ ∈ A ∩ S, Testable P K {η | e η θ < ρ + ρ} α β) :
    (∫⁻ x, R x A ∂P) ≤
      Fintype.card I * α + ((v / ENNReal.ofReal (D ^ (2 : ℕ))) * π W) / r +
      (ENNReal.ofReal (Real.exp (-(u + D))) * d)⁻¹ * (β * π A + π Sᶜ) := by
  have htst := testable_of_net e centers ρ cover tri tests
  have hw : d + r < ∞ := lt_of_le_of_lt hm (measure_lt_top π W)
  have hd' : d < ∞ := lt_of_le_of_lt le_self_add hw
  have hr' : r < ∞ := lt_of_le_of_lt le_add_self hw
  rw [← Real.rpow_two]
  refine hR.risk_le_of_test hA hW hd.ne' hd'.ne hr.ne' hr'.ne hm hD
    (by norm_num : (0 : ℝ) < 2) ?_ htst
  intro θ hθ
  obtain ⟨hk, hf, hvar⟩ := inKLRegion_of_tail hc (hh θ hθ) (ht θ hθ) hu hv
  exact ⟨hf, (ENNReal.toReal_lt_of_lt_ofReal hk).le, hvar.le⟩

end NonparametricBayes.Examples
