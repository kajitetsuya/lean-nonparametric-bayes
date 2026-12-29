/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.MeanSplitCharge

/-! # Convergence in variation for random binary laws
GV (2017), Theorem 7.16, pp. 175–176. This criterion applies
pathwise to data-dependent laws. It concerns posterior mass
outside a TV neighborhood.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_splitCost (G : Set (List Bool)) (p t : List Bool → ℝ)
    {u : Ω → List Bool → ℝ} (hm : ∀ l, Measurable (fun x => u x l)) :
    Measurable (fun x => splitCost G p t (u x)) := by
  simp only [splitCost,levelCharge_eq_sum]
  refine Measurable.tsum fun _ => Measurable.ennreal_ofReal (Finset.measurable_sum _ ?_)
  intro l _
  exact measurable_const.mul ((measurable_binaryGap _).comp (hm l))

theorem tv_consistency_of_split_risk {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    (hp : P ≪ uniformPaths Bool)
    (Q : Ω → Measure (ℕ → Bool)) [∀ x, IsProbabilityMeasure (Q x)]
    (V : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (V n)]
    {u : Ω → List Bool → ℝ} (hm : ∀ l, Measurable (fun x => u x l))
    (hu : ∀ n, ∀ᵐ x ∂V n, Q x ≪ uniformPaths Bool ∧ BinaryFlow (binaryMass (Q x)) (u x))
    (hl : ∀ l, 0 < binaryMass P l →
      Tendsto (fun n => splitRisk (V n) (binaryTransition P l) (fun x => u x l)) atTop (𝓝 0))
    {C : ℝ} {e : List Bool → ℝ}
    (hb : ∀ n l, 0 < binaryMass P l →
      splitRisk (V n) (binaryTransition P l) (fun x => u x l) ≤ C*(binaryTransition P l-1/2)^2 + e l)
    (he : ∀ l, 0 ≤ e l) (hs : Summable (levelCharge univ (binaryMass P) e)) :
    ∀ ε > 0, Tendsto (fun n => V n {x | ε ≤ tvDist P (Q x)}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨G,hG,ht⟩ := tv_split_criterion hp hε
  have hsum : Summable (levelCharge G (binaryMass P) e) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hs
    · intro n
      refine Finset.sum_nonneg fun l _ => ?_
      by_cases h : l ∈ G
      · rw [indicator_of_mem h];exact mul_nonneg measureReal_nonneg (he l)
      simp [h]
    intro n
    refine Finset.sum_le_sum fun l _ => ?_
    rw [indicator_of_mem (mem_univ _)]
    by_cases h : l ∈ G
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    exact mul_nonneg measureReal_nonneg (he l)
  let b := ENNReal.ofReal (ε^2/64)
  have hpos : b ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hz := expected_splitCost_tendsto (binaryFlow_binaryMass P) hm
    (fun n => (hu n).mono fun _ hx l => (hx.2.2 l).2.1) hl hb G hG hsum
  have hlim := ENNReal.Tendsto.mul hz (Or.inr (ENNReal.inv_ne_top.mpr hpos))
    (tendsto_const_nhds (x := b⁻¹)) (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro n
  change V n {x | ε ≤ tvDist P (Q x)} ≤ (∫⁻ x, splitCost G (binaryMass P) (binaryTransition P) (u x) ∂V n) * b⁻¹
  rw [← div_eq_mul_inv]
  refine le_trans (measure_mono_ae ?_)
    (meas_ge_le_lintegral_div (measurable_splitCost G (binaryMass P) (binaryTransition P) hm).aemeasurable
      hpos ENNReal.ofReal_ne_top)
  filter_upwards [hu n] with x hx using fun hd => ht (Q x) hx.1 (u x) hx.2 hd

end NonparametricBayes
