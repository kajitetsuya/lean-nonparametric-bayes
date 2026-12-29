/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.FlatSplits
public import NonparametricBayes.PolyaTree.UniformSplits

/-! # A common source for the first levels of a spike-and-slab tree
Castillo and Mismer, arXiv:1911.12106v2, Theorem 5 and proof of Theorem 3, pp. 21–24 of the PDF. At levels with weight one the posterior splits have beta laws. They are functions of the label counts and of a source that does not depend on the data. The two shapes of the slab can differ. The label counts are close to their means with probability tending to one, uniformly over all laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

attribute [local instance] isProbabilityMeasure_gammaUniformLaw

/-- Independent gamma and uniform variables at each child, with one shape for each side. -/
def slabUniformLaw (a : Bool → ℝ≥0) : Measure SplitInput :=
  Measure.infinitePi fun _ : List Bool => Measure.pi fun b : Bool => gammaUniformLaw (a b)

theorem isProbabilityMeasure_slabUniformLaw (a : Bool → ℝ≥0) :
    IsProbabilityMeasure (slabUniformLaw a) := by
  unfold slabUniformLaw
  infer_instance

/-- The normal coordinates of the source are independent standard normal variables. -/
theorem slabUniformLaw_normal_eq (a : Bool → ℝ≥0) : (slabUniformLaw a).map normalArray =
    Measure.infinitePi fun _ : List Bool => Measure.pi fun _ : Bool => gaussianReal 0 1 := by
  let f := fun _ : List Bool => fun z : Bool → ℝ × ℝ => fun i => normalCoordinate (z i)
  have hm (l) : Measurable (f l) := Measurable.of_eval fun i => measurable_normalCoordinate.comp (measurable_pi_apply _)
  have he (l : List Bool) : (Measure.pi fun b : Bool => gammaUniformLaw (a b)).map (f l) =
      Measure.pi fun _ : Bool => gaussianReal 0 1 := by
    rw [show f l = (fun z : Bool → ℝ × ℝ => fun i => normalCoordinate (z i)) from rfl,
      Measure.pi_map_pi (f := fun _ => normalCoordinate) (fun _ => measurable_normalCoordinate.aemeasurable)]
    simp_rw [map_normalCoordinate_eq_gaussianReal_zero]
  exact (Measure.infinitePi_map_pi _ (f := f) hm).trans (congrArg Measure.infinitePi (funext he))

theorem ae_goodInput_slabUniformLaw (a : Bool → ℝ≥0) : ∀ᵐ u ∂slabUniformLaw a, GoodInput u := by
  unfold slabUniformLaw GoodInput
  refine ae_all_iff.mpr fun l => ?_
  have he :=
      measurePreserving_eval_infinitePi
        (fun _ : List Bool => Measure.pi fun b : Bool => gammaUniformLaw (a b)) l
  apply he.quasiMeasurePreserving.ae (p := fun z => ∀ i : Bool, (z i).2 ∈ Ioo (0:ℝ) 1)
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval (fun b : Bool => gammaUniformLaw (a b)) i).quasiMeasurePreserving.ae
      (ae_gammaUniformLaw_good_mem_Ioo _)

theorem slabNode_law_eq (a : Bool → ℝ≥0) (k : Bool → ℕ) :
    (Measure.pi fun b : Bool => gammaUniformLaw (a b)).map (coupledNode k) =
      dirichletLaw fun i => a i+k i := by
  let g := fun i => countDraw (k i)
  have hm (i) : Measurable (g i) := measurable_countDraw.comp (measurable_const.prodMk measurable_id)
  have he :=
      Measure.pi_map_pi (μ := fun b : Bool => gammaUniformLaw (a b)) (f := g)
        (fun i => (hm i).aemeasurable)
  unfold g at he
  simp_rw [map_countDraw_eq_gammaCell] at he
  have hT : Measurable (fun x : Bool → ℝ × ℝ => fun i => countDraw (k i) (x i)) :=
    Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  rw [dirichletLaw,← he,Measure.map_map measurable_proportions hT]
  rfl

variable {n : ℕ}

/-- At the levels with weight one, the posterior splits have the law of the splits from the source. -/
theorem first_levels_eq {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) {w : ℕ → I} {N : ℕ}
    (hw : ∀ k < N, w k = 1) (y : TreeData n) :
    (nodePosterior (spikeTree w (dirichletLaw a)) n y).map ({l : List Bool | l.length < N}.domRestrict) =
      ((slabUniformLaw a).map (coupledSplits y)).map
        ({l : List Bool | l.length < N}.domRestrict) := by
  have h₁ : (slabUniformLaw a).map (coupledSplits y) =
      Measure.infinitePi fun l => dirichletLaw fun i => a i+nodeCounts y l i :=
    (Measure.infinitePi_map_pi _ (f := fun l => coupledNode (nodeCounts y l)) fun _ => measurable_coupledNode _).trans
      (congrArg Measure.infinitePi (funext fun l => slabNode_law_eq a _))
  rw [h₁,nodePosterior_apply,nodePrior,Measure.infinitePi_map_restrict',Measure.infinitePi_map_restrict']
  refine congrArg Measure.infinitePi (funext fun l => ?_)
  rw [spikeTree,hw _ l.2,Icc.coe_one,spikeSlab_one]
  exact splitUpdate_eq_dirichletLaw ha _

/-- The label counts are close to their means with probability tending to one, uniformly over all laws. -/
theorem exists_counts_close (d : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P],
      sampleLaw P n {y | ¬∀ j : List Bool, j.length ≤ d → ∀ i, |(nodeCounts y j i:ℝ)/n-binaryMass P (i::j)| ≤ δ} ≤ e n := by
  let t := min δ 1
  have ht : 0 < t := lt_min hδ one_pos
  let g := fun n : ℕ => 2^(d+2)*ENNReal.ofReal (2*exp (-(t^2/8*n)))
  refine ⟨g,?_,?_⟩
  · have h : Tendsto (fun n : ℕ => 2*exp (-(t^2/8*n))) atTop (𝓝 0) := by
      have h := (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < t^2/8))).const_mul 2
      rwa [mul_zero] at h
    have h₁ := ENNReal.Tendsto.const_mul (a := 2^(d+2)) (ENNReal.tendsto_ofReal h) (Or.inr (by finiteness))
    rwa [ENNReal.ofReal_zero,mul_zero] at h₁
  filter_upwards [eventually_ge_atTop 1] with n hn P _
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  let S : List Bool → Set (TreeData n) := fun l => if l.length < d+2 then {y | n*t ≤ |visits y l-n*binaryMass P l|} else ∅
  let q := fun k => if k < d+2 then ENNReal.ofReal (2*exp (-(t^2/8*n))) else 0
  have h₁ (l : List Bool) : sampleLaw P n (S l) ≤ q l.length := by
    by_cases hl : l.length < d+2
    · simp only [S,q,ite_eq_left hl]
      rw [← ofReal_measureReal]
      have h :=
          event_count_deviation_le (P := P) (n := n) (A := n) (t := t) (measurableSet_binaryCell l)
        (mul_le_of_le_one_right hn₀.le measureReal_le_one) ht (min_le_right _ _)
      refine ENNReal.ofReal_le_ofReal (h.trans_eq ?_)
      ring_nf
    · simp only [S,q,ite_eq_right hl,measure_empty,le_refl]
  refine (measure_mono fun y hy => ?_).trans ((level_union_le S q h₁).trans ?_)
  · by_contra hc
    rw [mem_iUnion,not_exists] at hc
    refine hy fun j hj i => ?_
    have h₂ := hc (i::j)
    simp only [S] at h₂
    rw [ite_eq_left (by simp only [List.length_cons]; lia)] at h₂
    have h₃ : |visits y (i::j)-n*binaryMass P (i::j)| < n*t := not_le.mp h₂
    have h₄ : (nodeCounts y j i:ℝ) = visits y (i::j) := count_routedLabels_eq_visits y j i
    rw [h₄,show visits y (i::j)/n-binaryMass P (i::j) = (visits y (i::j)-n*binaryMass P (i::j))/n by field_simp,
      abs_div,abs_of_pos hn₀,div_le_iff₀ hn₀]
    have h₅ : n*t ≤ δ*n := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn₀.le
    exact h₃.le.trans h₅
  · rw [tsum_eq_sum (s := Finset.range (d+2)) fun k hk => by
      simp only [q]
      rw [ite_eq_right (mt Finset.mem_range.mpr hk),mul_zero]]
    rw [Finset.sum_congr rfl fun k hk => by
      simp only [q]
      rw [ite_eq_left (Finset.mem_range.mp hk)],← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    have h₇ : ∑ k ∈ Finset.range (d+2), 2^k ≤ 2^(d+2) := (Nat.geomSum_lt le_rfl fun _ hk => Finset.mem_range.mp hk).le
    exact_mod_cast h₇

end NonparametricBayes
