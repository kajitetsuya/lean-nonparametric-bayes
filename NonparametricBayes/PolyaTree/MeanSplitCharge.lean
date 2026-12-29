/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.MeanSplitRisk

/-! # Averaging the cost over retained nodes
GV (2017), Theorem 7.16, pp. 175–176.
This comparison uses only nodewise marginal estimates and
summability after weighting by the true mass at each node.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {p t : List Bool → ℝ} {u : Ω → List Bool → ℝ}

theorem levelCharge_eq_sum (G : Set (List Bool)) (p f : List Bool → ℝ) (n : ℕ) :
    levelCharge G p f n = ∑ l ∈ binaryLevel n, G.indicator p l * f l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : l ∈ G <;> simp [h]

omit [IsProbabilityMeasure ν] in
theorem avg_level_nonneg (hp : BinaryFlow p t)
    (hu : ∀ᵐ x ∂ν, ∀ l, u x l ∈ Icc (0:ℝ) 1) (G : Set (List Bool)) (n : ℕ) :
    0 ≤ levelCharge G p (fun l => meanGap ν (t l) (fun x => u x l)) n := by
  rw [levelCharge_eq_sum]
  refine Finset.sum_nonneg fun l _ => mul_nonneg ?_
    (meanGap_nonneg (hp.2 l).2.1 (hu.mono fun _ hx => hx l))
  by_cases hl : l ∈ G
  · rw [indicator_of_mem hl];exact (hp.2 l).1
  simp [hl]

theorem lintegral_splitCost_eq (hp : BinaryFlow p t) (hm : ∀ l, Measurable (fun x => u x l))
    (hu : ∀ᵐ x ∂ν, ∀ l, u x l ∈ Icc (0:ℝ) 1) (G : Set (List Bool)) :
    (∫⁻ x, splitCost G p t (u x) ∂ν) =
      ∑' n, ENNReal.ofReal (levelCharge G p (fun l => meanGap ν (t l) (fun x => u x l)) n) := by
  let f := fun l x => G.indicator p l * binaryGap (t l) (u x l)
  have hf (l) : Measurable (f l) :=
    measurable_const.mul ((measurable_binaryGap _).comp (hm l))
  have hi (l) : Integrable (f l) ν :=
    (split_integrable (hp.2 l).2.1 (hm l) (hu.mono fun _ hx => hx l)).1.const_mul _
  have hn : ∀ᵐ x ∂ν, ∀ l, 0 ≤ f l x := by
    filter_upwards [hu] with x hx
    intro l
    refine mul_nonneg ?_ (binaryGap_bounds (hp.2 l).2.1 (hx l)).1
    by_cases hl : l ∈ G
    · rw [indicator_of_mem hl];exact (hp.2 l).1
    simp [hl]
  simp only [splitCost,levelCharge_eq_sum]
  rw [lintegral_tsum (f := fun n x => ENNReal.ofReal (∑ l ∈ binaryLevel n, f l x))
    (fun n => (Finset.measurable_sum _ fun l _ => hf l).ennreal_ofReal.aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ fun l _ => hi l)
    (hn.mono fun x hx => Finset.sum_nonneg fun l _ => hx l),integral_finsetSum _ (fun l _ => hi l)]
  unfold f meanGap
  simp_rw [integral_const_mul]

variable {V : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (V n)]

theorem expected_splitCost_tendsto (hp : BinaryFlow p t)
    (hm : ∀ l, Measurable (fun x => u x l))
    (hu : ∀ n, ∀ᵐ x ∂V n, ∀ l, u x l ∈ Icc (0:ℝ) 1)
    (hl : ∀ l, 0 < p l → Tendsto (fun n => splitRisk (V n) (t l) (fun x => u x l)) atTop (𝓝 0))
    {C : ℝ} {e : List Bool → ℝ}
    (hb : ∀ n l, 0 < p l → splitRisk (V n) (t l) (fun x => u x l) ≤ C*(t l-1/2)^2 + e l)
    (G : Set (List Bool)) (hs : Summable (levelCharge G p (fun l => (t l-1/2)^2)))
    (he : Summable (levelCharge G p e)) :
    Tendsto (fun n => ∫⁻ x, splitCost G p t (u x) ∂V n) atTop (𝓝 0) := by
  let a := fun n k => levelCharge G p (fun l => meanGap (V n) (t l) (fun x => u x l)) k
  let b := fun k => (8+8*C)*levelCharge G p (fun l => (t l-1/2)^2) k + 8*levelCharge G p e k
  have hB : Summable b := (hs.mul_left _).add (he.mul_left _)
  have ha (n k) : a n k ≤ b k := by
    unfold a b
    simp only [levelCharge_eq_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hg : l ∈ G
    · rw [indicator_of_mem hg]
      rcases (hp.2 l).1.eq_or_lt with h|h
      · simp [← h]
      have hj := meanGap_le (hp.2 l).2.1 (hm l) ((hu n).mono fun _ hx => hx l)
      nlinarith [mul_le_mul_of_nonneg_left hj h.le,mul_le_mul_of_nonneg_left (hb n l h) h.le]
    simp [hg]
  have ht (k) : Tendsto (fun n => a n k) atTop (𝓝 0) := by
    unfold a
    simp only [levelCharge_eq_sum]
    suffices hh : ∀ l, Tendsto (fun n => G.indicator p l *
        meanGap (V n) (t l) (fun x => u x l)) atTop (𝓝 0) by
      simpa using tendsto_finsetSum (binaryLevel k) (fun l _ => hh l)
    intro l
    by_cases hg : l ∈ G
    · rw [indicator_of_mem hg]
      rcases (hp.2 l).1.eq_or_lt with h|h
      · simp [← h]
      simpa using (meanGap_tendsto (hp.2 l).2.1 (hm l)
        (fun n => (hu n).mono fun _ hx => hx l) (hl l h)).const_mul (p l)
    simp [hg]
  have hin := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := fun n k => ENNReal.ofReal (a n k)) (f := fun _ => 0) (fun k => ENNReal.ofReal (b k))
    (fun _ => measurable_of_countable _) (fun n => .of_forall fun k => ENNReal.ofReal_le_ofReal (ha n k))
    (by rw [lintegral_count];exact hB.tsum_ofReal_lt_top.ne)
    (.of_forall fun k => by simpa using ENNReal.tendsto_ofReal (ht k))
  simp only [lintegral_count,tsum_zero] at hin
  simpa only [lintegral_splitCost_eq hp hm (hu _),a] using hin

end NonparametricBayes
