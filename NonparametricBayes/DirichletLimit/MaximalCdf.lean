/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.MaximalBlocks
public import NonparametricBayes.DirichletLimit.SortedData
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Uniform almost sure error of empirical cdfs, including at atoms
GV (2017), Theorem 12.5, pp. 366–367, Take a countable maximal inequality on complementary half-lines and approach every threshold strictly from above.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped Topology

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- The cdf of `P`, with values in the unit interval. -/
def populationCdf (P : Measure ℝ) [IsProbabilityMeasure P] (t : ℝ) : UnitTime :=
  ⟨P.real (Iic t),measureReal_nonneg,measureReal_le_one⟩

/-- The first `n` terms of the sequence `z`. -/
def observed (z : ℕ → ℝ) (n : ℕ) (i : Fin n) := z i

def openAbove (t : ℝ) := (Ioi t).indicator fun _ => (1:ℝ)

theorem tendsto_upward {t : ℝ} {q : ℕ → ℚ} (ht : ∀ i, t < q i)
    (hq : Tendsto (fun i => (q i:ℝ)) atTop (𝓝 t)) (x : ℝ) :
    Tendsto (fun i => upward (q i) x) atTop (𝓝 (openAbove t x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt x t with hx|hx
  · filter_upwards with i
    simp [openAbove,upward,hx.not_gt,(hx.trans_lt (ht i)).not_ge]
  filter_upwards [hq.eventually (gt_mem_nhds hx)] with i hi
  simp [openAbove,upward,hx,hi.le]

theorem tendsto_integral_upward {t : ℝ} {q : ℕ → ℚ} (ht : ∀ i, t < q i)
    (hq : Tendsto (fun i => (q i:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun i => ∫ x, upward (q i) x ∂P) atTop (𝓝 (∫ x, openAbove t x ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun i => (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable)
    (integrable_const _) ?_ (ae_of_all _ (tendsto_upward ht hq))
  intro i
  filter_upwards with x
  simp only [upward,indicator]
  split_ifs <;> simp

theorem abs_centeredCount_le {z : ℕ → ℝ} {k : ℕ} {b : ℝ}
    (h : ∀ q : ℚ, |centeredCount P z k (upward q)| ≤ b) (t : ℝ) :
    |centeredCount P z k (openAbove t)| ≤ b := by
  choose q hq using fun i : ℕ =>
    exists_rat_btwn (show t < t+(1:ℝ)/(i+1) from lt_add_of_pos_right _ (by positivity))
  have hl : Tendsto (fun i => (q i:ℝ)) atTop (𝓝 t) := by
    have hu := tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun i => (hq i).1.le) (fun i => (hq i).2.le)
  have ht := fun i => (hq i).1
  have hs : Tendsto (fun i => centeredCount P z k (upward (q i))) atTop
      (𝓝 (centeredCount P z k (openAbove t))) :=
    tendsto_finsetSum _ fun j _ =>
      (tendsto_upward ht hl (z j)).sub (tendsto_integral_upward ht hl)
  exact le_of_tendsto hs.abs (.of_forall fun i => h _)

theorem centeredCount_eq_populationCdf (P : Measure ℝ) [IsProbabilityMeasure P] (z : ℕ → ℝ)
    {n : ℕ} (hn : 0 < n) (t : ℝ) :
    centeredCount P z n (openAbove t) =
      n*((populationCdf P t:ℝ) - (empiricalCdf (observed z n) t:ℝ)) := by
  have he : (∫ x, openAbove t x ∂P) = 1-P.real (Iic t) := by
    have hu : (∫ x, openAbove t x ∂P) = P.real (Ioi t) := integral_indicator_one measurableSet_Ioi
    rw [hu,← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic]
  have hf (i : ℕ) : openAbove t (z i) = 1-(if z i ≤ t then (1:ℝ) else 0) := by
    by_cases h : z i ≤ t
    · simp [openAbove,h,h.not_gt]
    simp [openAbove,h,lt_of_not_ge h]
  change centeredCount P z n (openAbove t) =
    n*(P.real (Iic t) - (empiricalCdf (observed z n) t:ℝ))
  rw [empiricalCdf_eq,centeredCount]
  unfold observed
  rw [Fin.sum_univ_eq_sum_range (fun i => if z i ≤ t then (1:ℝ) else 0)]
  simp only [he,hf,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  ring

theorem ae_eventually_empiricalCdf_error_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℕ → ℝ}
    {C : ℝ} (h : MaximalBound μ P Z C) (hc : 0 ≤ C) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      |(empiricalCdf (observed (Z ω) n) t:ℝ)-(populationCdf P t:ℝ)| ≤
        2*(C+2)*frequency n := by
  filter_upwards [h.ae_eventually_abs_centeredCount_le hc] with ω hω
  filter_upwards [hω,eventually_gt_atTop 0] with n hn hp
  intro t
  have he := abs_centeredCount_le hn t
  rw [centeredCount_eq_populationCdf P _ hp,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm]
      at he
  exact le_of_mul_le_mul_left he (by positivity)

end NonparametricBayes.KieferCoupling
