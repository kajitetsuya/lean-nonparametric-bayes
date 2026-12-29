/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.RandomThreshold
public import NonparametricBayes.Semiparametric.NormalMedian

/-! # Coverage from weak convergence of a sampling pivot
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF pp. 19–20. The sign of the pivot is chosen so that its comparison with each endpoint is increasing.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology
variable {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Z L U : ∀ i, Ω i → ℝ} {Q : ProbabilityMeasure ℝ} {p q : ℝ}

theorem tendsto_outer_row (l : Filter I) (P : ∀ i, Measure (Ω i)) :
    Tendsto (fun d : Σ i, Ω i => d.1) (outerLimit l P) l := by
  intro s hs
  change Tendsto (fun i => P i {x | (⟨i,x⟩ : Σ i, Ω i).1 ∉ s}) l (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs] with i hi
  simp [hi]

theorem pivot_coverage (hm : ∀ i, Measurable (Z i))
    (h : Tendsto (fun i => law (P i) (hm i)) l (𝓝 Q))
    (ha : (Q : Measure ℝ) ≪ volume) (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (hl : ∀ i, Measurable (L i)) (ho : ∀ᶠ i in l, ∀ x, L i x ≤ U i x)
    (hL : Tendsto (fun d : Σ i, Ω i => L d.1 d.2) (outerLimit l P) (𝓝 (inverseCDF Q p)))
    (hU : Tendsto (fun d : Σ i, Ω i => U d.1 d.2) (outerLimit l P) (𝓝 (inverseCDF Q q))) :
    Tendsto (fun i => (P i).real {x | Z i x ∈ Ioc (L i x) (U i x)}) l (𝓝 (q-p)) := by
  have hh := (tendsto_random_threshold (T := U) hm h ha hq hU).sub
    (tendsto_random_threshold (T := L) hm h ha hp hL)
  refine hh.congr' ?_
  filter_upwards [ho] with i hi
  have he : {x | Z i x ∈ Ioc (L i x) (U i x)} =
      {x | Z i x ≤ U i x} \ {x | Z i x ≤ L i x} := by
    ext x
    simp only [mem_ofPred_eq,Set.mem_sdiff,mem_Ioc,not_le,and_comm]
  rw [he]
  exact (measureReal_sdiff (μ := P i)
    (show {x | Z i x ≤ L i x} ⊆ {x | Z i x ≤ U i x} from fun x hx => le_trans hx (hi x))
    (measurableSet_le (hm i) (hl i))).symm

theorem tendsto_reverse_normal {v : ℝ≥0} (hm : ∀ i, Measurable (Z i))
    (h : Tendsto (fun i => law (P i) (hm i)) l (𝓝 (centered v))) :
    Tendsto (fun i => law (P i) (hm i).neg) l (𝓝 (centered v)) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (show Continuous (fun x : ℝ => -x) by fun_prop)
  have he : (centered v).map (fun x => -x) = centered v := by
    apply Subtype.ext
    exact normal_reflection_eq v
  rw [he] at ht
  refine ht.congr fun i => ?_
  apply Subtype.ext
  exact Measure.map_map (by fun_prop : Measurable (fun x : ℝ => -x)) (hm i)

end NonparametricBayes.FractionalPosterior
