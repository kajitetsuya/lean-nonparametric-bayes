/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import NonparametricBayes.Survival.LaplaceVector
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # The Cramér–Wold device along any filter
The laws may be indexed by any type and converge along any filter, which need not be countably generated. The proof takes a
sequence out of a failure of convergence. Basis projections give tightness, and characteristic functions identify the limit.
The device for sequences is due to Cramér and Wold, J. London Math. Soc. 11 (1936), pp. 290–294.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace NonparametricBayes.LaplaceVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem charFun_projected_eq_charFun (R : ProbabilityMeasure E) (v : E) :
    charFun ((projected R v : ProbabilityMeasure ℝ) : Measure ℝ) 1 = charFun (R : Measure E) v := by
  have h₃ : ((projected R v : ProbabilityMeasure ℝ) : Measure ℝ) = (R : Measure E).map fun x => inner ℝ v x := rfl
  rw [h₃,charFun_apply,charFun_apply,integral_map (measurable_inner_left v).aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [real_inner_comm]

omit [FiniteDimensional ℝ E] in
theorem continuous_projected (v : E) : Continuous fun R : ProbabilityMeasure E => projected R v :=
  ProbabilityMeasure.continuous_map (continuous_const.inner continuous_id)

theorem measure_dense_eq {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : Set E} (hd : Dense D)
    (h : ∀ v ∈ D, charFun μ v = charFun ν v) : μ = ν :=
  Measure.ext_of_charFun (Continuous.ext_on hd continuous_charFun continuous_charFun h)

theorem projected_dense_eq {R Q : ProbabilityMeasure E} {D : Set E} (hd : Dense D)
    (h : ∀ v ∈ D, projected R v = projected Q v) : R = Q :=
  Subtype.ext (@measure_dense_eq E _ _ _ _ _ R.1 Q.1 R.2 Q.2 D hd fun v hv =>
    (charFun_projected_eq_charFun R v).symm.trans
      ((congrArg (fun S : ProbabilityMeasure ℝ => charFun (S : Measure ℝ) 1) (h v hv)).trans
        (charFun_projected_eq_charFun Q v)))

theorem tight_basis {μ : ℕ → Measure E}
    (h : ∀ j, IsTightMeasureSet (range fun n => (μ n).map fun x => inner ℝ (stdOrthonormalBasis ℝ E j) x)) :
    IsTightMeasureSet (range μ) := by
  refine isTightMeasureSet_of_forall_basis_tendsto (stdOrthonormalBasis ℝ E) fun j => ?_
  refine (isTightMeasureSet_iff_tendsto_measure_norm_gt.mp (h j)).congr fun r => ?_
  simp only [iSup_range]
  refine iSup_congr fun n => ?_
  exact Measure.map_apply (measurable_inner_left _) (measurableSet_lt measurable_const measurable_norm)

/-- Cramér–Wold along any filter. -/
theorem tendsto_weak_of_projected {A : Type*} {l : Filter A} {P : A → ProbabilityMeasure E}
    {Q : ProbabilityMeasure E}
    (h : ∀ v, Tendsto (fun i => projected (P i) v) l (𝓝 (projected Q v))) : Tendsto P l (𝓝 Q) := by
  let := metrizableSpaceMetric (ProbabilityMeasure ℝ)
  by_contra hn
  obtain ⟨U,hU,hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨D,hD,hd⟩ := exists_countable_dense E
  let b := stdOrthonormalBasis ℝ E
  let S := D ∪ range b
  have hS : S.Countable := hD.union (countable_range b)
  have hne : S.Nonempty := hd.nonempty.mono subset_union_left
  obtain ⟨u,hu⟩ := hS.exists_eq_range hne
  have hs (n : ℕ) : ∃ i, P i ∉ U ∧ ∀ k ≤ n, dist (projected (P i) (u k)) (projected Q (u k)) < 1/((n:ℝ)+1) := by
    have he : ∀ᶠ i in l, ∀ k ∈ Finset.range (n+1), dist (projected (P i) (u k)) (projected Q (u k)) < 1/((n:ℝ)+1) :=
      (Finset.eventually_all _).mpr fun k _ => Metric.tendsto_nhds.mp (h (u k)) _ (by positivity)
    obtain ⟨i,hi,hj⟩ := (hf.and_eventually he).exists
    exact ⟨i,hi,fun k hk => hj k (Finset.mem_range.mpr (by omega))⟩
  choose i hi hc using hs
  have hp (v) (hv : v ∈ S) : Tendsto (fun n => projected (P (i n)) v) atTop (𝓝 (projected Q v)) := by
    rw [hu] at hv
    obtain ⟨k,rfl⟩ := hv
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ((eventually_ge_atTop k).mono fun n hn => (hc n k hn).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have ht : IsTightMeasureSet (range fun n => (P (i n) : Measure E)) := by
    refine tight_basis fun j => ?_
    exact isTightMeasureSet_of_tendsto_charFun (μ := fun n => ((projected (P (i n)) (b j) : ProbabilityMeasure ℝ) : Measure ℝ))
      (f := charFun (projected Q (b j) : Measure ℝ)) continuous_charFun.continuousAt
        (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (hp (b j) (Or.inr ⟨j,rfl⟩)))
  have hk : IsCompact (closure (range fun n => P (i n))) := by
    refine isCompact_closure_of_isTightMeasureSet (ht.subset ?_)
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  have hl : Tendsto (fun n => P (i n)) atTop (𝓝 Q) := by
    refine hk.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun n => subset_closure ⟨n,rfl⟩) ?_
    intro R _ hR
    refine projected_dense_eq hd fun v hv => ?_
    have h₁ : NeBot (𝓝 (projected R v) ⊓ map ((fun R => projected R v) ∘ fun n => P (i n)) atTop) :=
      hR.continuousAt_comp (continuous_projected v).continuousAt
    exact eq_of_nhds_neBot (h₁.mono (inf_le_inf_left _ (hp v (Or.inl hv)))) 
  obtain ⟨n,hn⟩ := (hl.eventually hU).exists
  exact hi n hn

end NonparametricBayes.LaplaceVector
