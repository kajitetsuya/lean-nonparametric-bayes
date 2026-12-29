/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScoreDerivative
public import NonparametricBayes.Coverage.ContinuousObjective
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A measurable empirical Bayes rule and conditions on every maximum
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.5)–(2.7), p. 6. A positive maximizer has nonnegative score even at the upper endpoint. Positive scores on an initial interval exclude all its points below the right endpoint.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries WhiteNoise
open scoped Topology
variable {k y : Seq} {n A a b : ℝ}

def maximizes (k : Seq) (n A : ℝ) (y : Seq) (a : ℝ) :=
  a ∈ Icc (0:ℝ) A ∧ ∀ b ∈ Icc (0:ℝ) A, objectiveValue k n y b ≤ objectiveValue k n y a

theorem score_nonneg (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (hy : regularData k n y)
    (hm : maximizes k n A y a) (ha : 0 < a) : 0 ≤ score k n y a := by
  have ht := (hasDerivAt_objectiveValue hk hn hy ha).tendsto_slope.mono_left (nhdsLT_le_nhdsNE a)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)]
    with x hx hx'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm.2 x ⟨hx'.le,hx.le.trans hm.1.2⟩))
    (sub_nonpos.mpr hx.le)

theorem maximum_ge (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (hy : regularData k n y)
    (hm : maximizes k n A y a) (hb : b ∈ Icc (0:ℝ) A)
    (h : ∀ x ∈ Ioo (0:ℝ) b, 0 < score k n y x) : b ≤ a := by
  have hu : StrictMonoOn (objectiveValue k n y) (Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_objectiveValue hk hn hy).mono Icc_subset_Ici_self) ?_
    rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_objectiveValue hk hn hy hx.1).deriv]
    exact h x hx
  by_contra! he
  exact (hm.2 b hb).not_gt (hu ⟨hm.1.1,he.le⟩ ⟨hb.1,le_rfl⟩ he)

def finiteObjective (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (A : ℝ)
    (N : ℕ) (y : Seq) : C(Icc (0:ℝ) A,ℝ) :=
  ⟨fun a => prefixSum (criterion k n y a) N,
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_prefixSum hk hn y N x).continuousAt).comp
      continuous_subtypeVal⟩

theorem finite_continuous (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (A : ℝ) (N : ℕ) :
    Continuous (finiteObjective hk hn A N) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : Seq × Icc (0:ℝ) A =>
    ∑ i ∈ Finset.range N, criterion k n z.1 z.2 i
  refine continuous_finsetSum _ fun i _ => ?_
  have hu (z : Seq × Icc (0:ℝ) A) : 0 < 1+odds k n z.2 i :=
    add_pos one_pos (odds_pos hk hn _ _)
  have ho : Continuous (fun z : Seq × Icc (0:ℝ) A => odds k n z.2 i) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_odds k n x i).continuousAt).comp
      (continuous_subtypeVal.comp continuous_snd)
  exact ((ho.div (continuous_const.add ho) (fun z => (hu z).ne')).mul
    (continuous_const.mul (((continuous_apply i).comp continuous_fst).pow 2)) |>.sub
    ((continuous_const.add ho).log (fun z => (hu z).ne'))).div_const _

theorem selector_exists (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (hA : 0 ≤ A) :
    ∃ f : Seq → ℝ, Measurable f ∧ (∀ y, f y ∈ Icc (0:ℝ) A) ∧
      ∀ y, regularData k n y → maximizes k n A y (f y) := by
  have : Nonempty (Icc (0:ℝ) A) := ⟨⟨0,le_rfl,hA⟩⟩
  let F := finiteObjective hk hn A
  refine ⟨chooseMax F,chooseMax_measurable (finite_continuous hk hn A),chooseMax_mem F,
    fun y hy => ⟨chooseMax_mem F y,?_⟩⟩
  have ht :=
      (tendstoUniformlyOn_uniform hn hy).mono (show Icc (0:ℝ) A ⊆ Ici 0 from Icc_subset_Ici_self)
  exact le_chooseMax (F := F) (y := y) (g := objectiveValue k n y)
    (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp ht)

end NonparametricBayes.AdaptiveCredibleBall
