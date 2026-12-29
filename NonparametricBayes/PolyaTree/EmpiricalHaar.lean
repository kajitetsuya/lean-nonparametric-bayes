/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CountBias

/-! # Haar centering at empirical coefficients
Castillo (2017), (11), p. 2080, and Theorem 3, p. 2081.
At any fixed node the scaled centering discrepancy tends
to zero uniformly in all observation vectors, whenever
the cutoffs eventually retain the node.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset Real
open scoped NNReal Topology
namespace NonparametricBayes

variable {n : ℕ} {a : ℕ → ℝ≥0}

def empiricalHaar (y : TreeData n) (l : List Bool) := haarMass (visits y) l / n

def projectedHaar (k : ℕ) (y : TreeData n) (l : List Bool) :=
  if l.length ≤ k then empiricalHaar y l else 0

def centeringGap (a : ℕ → ℝ≥0) (k : ℕ) (y : TreeData n) (l : List Bool) :=
  √(n:ℝ)*(haarMass (binaryMass (meanPosteriorLaw a y)) l - projectedHaar k y l)

theorem empiricalHaar_eq (y : TreeData n) (l : List Bool) :
    empiricalHaar y l = (∑ i, (√2)^l.length *
      ((binaryCell (false::l)).indicator (1 : (ℕ → Bool) → ℝ) (y i) -
       (binaryCell (true::l)).indicator (1 : (ℕ → Bool) → ℝ) (y i))) / n := by
  rw [empiricalHaar,haarMass,visits,visits,← sum_sub_distrib,mul_sum]

theorem centeringGap_eq_haarMass (a : ℕ → ℝ≥0) (y : TreeData n) (hn : 0 < n)
    {k : ℕ} {l : List Bool} (hk : l.length ≤ k) :
    centeringGap a k y l = haarMass (countBias a y) l / √(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [centeringGap,projectedHaar,ite_eq_left hk,empiricalHaar,
    eq_div_iff (by positivity),mul_right_comm,← sq,sq_sqrt hp.le]
  unfold haarMass countBias
  field_simp
  ring

theorem tendsto_centeringGap (ha : ∀ j, 0 < a j) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (y : ∀ n, TreeData n) (l : List Bool) :
    Tendsto (fun n => centeringGap a (k n) (y n) l) atTop (𝓝 0) := by
  let M := 2*(√2)^l.length*(∑ j ∈ range (l.length+1), (a j:ℝ))
  have ht : Tendsto (fun n : ℕ => M/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hk.eventually (eventually_ge_atTop l.length),
    ht.eventually (gt_mem_nhds he)] with n hn hl hh
  rw [Real.dist_eq,sub_zero,centeringGap_eq_haarMass a _ hn hl,abs_div,
      abs_of_nonneg (sqrt_nonneg _)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (countBias_haar_le ha (y n) (E := fun j => (a j:ℝ)) (countCorrection_le ha _) l)
    (sqrt_nonneg _)) hh

theorem measurable_centeringGap (a : ℕ → ℝ≥0) (k n : ℕ) (l : List Bool) :
    Measurable (fun y : TreeData n => centeringGap a k y l) := by
  have hy (j : List Bool) : Measurable
      (fun y : TreeData n => binaryMass (meanPosteriorLaw a y) j) := by
    unfold binaryMass Measure.real
    simp_rw [fun y : TreeData n => meanPosteriorLaw_apply a y (measurableSet_binaryCell j)]
    exact (Kernel.measurable_coe (dirichletTree Bool)
      (measurableSet_binaryCell j)).lintegral_kernel.ennreal_toReal
  have he : Measurable (fun y : TreeData n => projectedHaar k y l) := by
    unfold projectedHaar
    split
    · exact (measurable_const.mul ((measurable_visits n _).sub (measurable_visits n _))).div_const _
    exact measurable_const
  exact measurable_const.mul ((measurable_const.mul ((hy _).sub (hy _))).sub he)

end NonparametricBayes
