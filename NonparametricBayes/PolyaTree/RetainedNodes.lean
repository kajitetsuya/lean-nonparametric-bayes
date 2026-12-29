/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PathVariation

/-! # Restriction to paths of bounded prefix density
GV (2017), Theorem 7.16, pp. 175–176. The truncation depends
only on the true law. Absolute continuity suffices to make
the discarded true mass arbitrarily small.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {P Q : Measure (ℕ → Bool)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def densityRegion (P : Measure (ℕ → Bool)) (M : ℕ) :=
  {x | ∀ k, (pathScale Bool k * P (pathCell x k)).toReal ≤ M}

theorem measurableSet_densityRegion (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P] (M : ℕ) :
    MeasurableSet (densityRegion P M) := by
  simp only [densityRegion,ofPred_forall]
  refine MeasurableSet.iInter fun n => ?_
  have hm := (cell_mass_measurable P n).mono ((pathFiltration Bool).le n) le_rfl
  exact measurableSet_le (show Measurable (fun x => (pathScale Bool n * P (pathCell x n)).toReal) from
    (measurable_const.mul hm).ennreal_toReal) measurable_const

theorem tendsto_measure_compl_densityRegion (hp : P ≪ uniformPaths Bool) :
    Tendsto (fun M => P ((densityRegion P M)ᶜ)) atTop (𝓝 0) := by
  have hm : Antitone (fun M => (densityRegion P M)ᶜ) := by
    intro i j hij
    exact compl_subset_compl.mpr (fun x hx k => (hx k).trans (Nat.cast_le.mpr hij))
  have ht := tendsto_measure_iInter_atTop (μ := P)
    (fun i => (measurableSet_densityRegion P i).compl.nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  have he : P (⋂ i, (densityRegion P i)ᶜ) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp.ae_le (tendsto_path_density hp (c := pathScale Bool)
      (fun n => (pathScale_mem_Ioo_zero Bool n).2.ne) uniformPaths_cell_eq_one),
      hp.ae_le (Measure.rnDeriv_ne_top P (uniformPaths Bool))] with x hx hq
    obtain ⟨b,hb⟩ := ((ENNReal.tendsto_toReal hq).comp hx).bddAbove_range
    obtain ⟨M,hM⟩ := exists_nat_gt b
    intro h
    exact mem_iInter.mp h M (fun k => (hb (mem_range_self k)).trans hM.le)
  rwa [he] at ht

theorem sum_binaryLevel_le_measureReal_compl (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    {G : Set (List Bool)} {S : Set (ℕ → Bool)}
    (hg : ∀ x ∈ S, ∀ n, pathNode x n ∈ G) (n : ℕ) :
    (∑ l ∈ binaryLevel n, Gᶜ.indicator (binaryMass P) l) ≤ P.real (Sᶜ) := by
  classical
  let f := Gᶜ.indicator (fun _ => (1:ℝ≥0∞))
  have hv : (∫⁻ x, f (pathNode x n) ∂P) ≤ P (Sᶜ) := by
    refine le_trans (lintegral_mono (g := Sᶜ.indicator 1) ?_) (lintegral_indicator_one_le _)
    intro x
    by_cases hx : x ∈ S
    · simp [f,hx,hg x hx n]
    by_cases hu : pathNode x n ∈ G <;> simp [hx,f,hu]
  rw [lintegral_eq_sum_binaryLevel] at hv
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) hv
  rw [ENNReal.toReal_sum (fun l _ => ENNReal.mul_ne_top (by
    unfold f
    by_cases h : l ∈ G <;> simp [h]) (measure_ne_top _ _))] at ht
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) ht
  intro l _
  by_cases h : l ∈ G <;> simp [h,f,binaryMass,measureReal_def]

theorem exists_retained_nodes (hp : P ≪ uniformPaths Bool) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ G : Set (List Bool), (∀ b l, b::l ∈ G → l ∈ G) ∧
      Summable (levelCharge G (binaryMass P) (fun l => (binaryTransition P l-1/2)^2)) ∧
      ∃ S : Set (ℕ → Bool), P (Sᶜ) < δ ∧ ∀ x ∈ S, ∀ n, pathNode x n ∈ G := by
  obtain ⟨M,hM⟩ := ((tendsto_measure_compl_densityRegion hp).eventually (gt_mem_nhds hd)).exists
  let G := {l | ∃ x ∈ densityRegion P M, x ∈ binaryCell l}
  refine ⟨G,?_,?_,densityRegion P M,hM,?_⟩
  · rintro b l ⟨x,hx,h⟩
    rw [binaryCell_cons] at h
    exact ⟨x,hx,h.1⟩
  · refine midpoint_charge_summable (binaryFlow_binaryMass P) (Real.sqrt_nonneg (M:ℝ)) ?_
    rintro l ⟨x,hx,hl⟩
    have he := binaryCell_eq_pathCell x l.length
    rw [show pathNode x l.length = l from hl] at he
    have hb := hx l.length
    rw [← he,ENNReal.toReal_mul,pathScale,ENNReal.toReal_pow,ENNReal.toReal_natCast,
      Fintype.card_bool] at hb
    have hu : binaryMass P l ≤ M * (1/2:ℝ)^l.length := by
      rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
      simpa only [Nat.cast_ofNat,binaryMass,measureReal_def] using hb
    change binaryMass P l ≤ Real.sqrt M * (Real.sqrt (binaryMass P l) * Real.sqrt _)
    have hn : 0 ≤ binaryMass P l := measureReal_nonneg
    rw [mul_left_comm,← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact (Real.mul_self_sqrt hn).symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hu) (Real.sqrt_nonneg _))
  · intro x hx n
    exact ⟨x,hx,by rw [binaryCell_eq_pathCell];exact fun _ _ => rfl⟩

end NonparametricBayes
