/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.NodeTree

/-! # Spike-and-slab splits
Castillo and Mismer, arXiv:1911.12106v2, (12) and (17)–(19), PDF pp. 6–8 and 19. A split is fair with some probability, and otherwise it has a slab law. The update keeps this form. The slab probability changes through a Bayes factor against fair splits.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal
namespace NonparametricBayes

/-- The fair split. -/
def fairSplit : Bool → ℝ := fun _ => 1/2

/-- A fair split with probability `1-w`, and a draw from the slab otherwise. -/
def spikeSlab (w : ℝ) (ν : Measure (Bool → ℝ)) : Measure (Bool → ℝ) :=
  ENNReal.ofReal (1-w) • Measure.dirac fairSplit+ENNReal.ofReal w • ν

/-- The likelihood of the slab relative to fair splits. -/
def slabFactor (ν : Measure (Bool → ℝ)) (y : List Bool) : ℝ≥0∞ := 2^y.length*∫⁻ p, categoricalWeight y p ∂ν

/-- The posterior probability of the slab. -/
def slabWeight (w : ℝ) (ν : Measure (Bool → ℝ)) (y : List Bool) : ℝ≥0∞ :=
  ENNReal.ofReal w*slabFactor ν y/(ENNReal.ofReal (1-w)+ENNReal.ofReal w*slabFactor ν y)

theorem isProbabilityMeasure_spikeSlab {w : ℝ} (h₀ : 0 ≤ w) (h₁ : w ≤ 1) (ν : Measure (Bool → ℝ))
    [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (spikeSlab w ν) where
  measure_univ := by
    rw [spikeSlab,add_apply,smul_apply,smul_apply,measure_univ,measure_univ,smul_eq_mul,
      smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (by linarith) h₀,sub_add_cancel,ENNReal.ofReal_one]

theorem spikeSlab_interior (w : ℝ) {ν : Measure (Bool → ℝ)} (h : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) :
    ∀ᵐ p ∂spikeSlab w ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 := by
  refine ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure ?_ _,Measure.ae_smul_measure h _⟩
  have h₁ : MeasurableSet {p : Bool → ℝ | ∀ i, 0 < p i} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  have hm : MeasurableSet {p : Bool → ℝ | (∀ i, 0 < p i) ∧ ∑ i, p i = 1} :=
    h₁.inter (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)
  refine (ae_dirac_iff hm).mpr ⟨fun _ => by norm_num [fairSplit],?_⟩
  simp only [fairSplit,Fintype.sum_bool]
  norm_num

theorem fair_weight_eq (y : List Bool) : categoricalWeight y fairSplit = (2^y.length)⁻¹ := by
  induction y with
  | nil => simp [categoricalWeight]
  | cons b y ih =>
    have h : categoricalWeight (b::y) fairSplit = ENNReal.ofReal (1/2)*categoricalWeight y fairSplit := by
      simp [categoricalWeight,fairSplit]
    rw [h,ih,List.length_cons,pow_succ',ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by simp)),one_div,
      ENNReal.ofReal_inv_of_pos two_pos]
    simp

theorem lintegral_categoricalWeight_eq (ν : Measure (Bool → ℝ)) (y : List Bool) :
    ∫⁻ p, categoricalWeight y p ∂ν = (2^y.length)⁻¹*slabFactor ν y := by
  rw [slabFactor,← mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]

variable {w : ℝ} {ν : Measure (Bool → ℝ)} [IsProbabilityMeasure ν]

theorem slabFactor_mem_Ioo_zero (h : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) (y : List Bool) :
    slabFactor ν y ∈ Ioo 0 ∞ := by
  have h₁ := lintegral_categoricalWeight_mem_Ioo_zero h y
  exact ⟨ENNReal.mul_pos (by simp) h₁.1.ne',ENNReal.mul_lt_top (by simp) h₁.2⟩

theorem lintegral_spikeSlab_eq (w : ℝ) (ν : Measure (Bool → ℝ)) (y : List Bool) : ∫⁻ p,
    categoricalWeight y p ∂spikeSlab w ν =
    (2^y.length)⁻¹*(ENNReal.ofReal (1-w)+ENNReal.ofReal w*slabFactor ν y) := by
  rw [spikeSlab,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac' _
      (measurable_categoricalWeight y),fair_weight_eq,lintegral_categoricalWeight_eq]
  simp only [smul_eq_mul]
  ring

/-- The update of a spike-and-slab split is a spike-and-slab split. -/
theorem measure_splitUpdate_eq (h₀ : 0 ≤ w) (h₁ : w ≤ 1)
    (h : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) (y : List Bool)
    {U : Set (Bool → ℝ)} (hU : MeasurableSet U) :
    splitUpdate (spikeSlab w ν) y U = (1-slabWeight w ν y)*Measure.dirac fairSplit U+
      slabWeight w ν y*splitUpdate ν y U := by
  have := isProbabilityMeasure_spikeSlab h₀ h₁ ν
  have hT := slabFactor_mem_Ioo_zero h y
  have hz := lintegral_categoricalWeight_mem_Ioo_zero (spikeSlab_interior w h) y
  have hν := splitUpdate_integral_eq h y hU
  let c : ℝ≥0∞ := (2^y.length)⁻¹
  have hc : c ≠ 0 := by simp [c]
  have hc' : c ≠ ∞ := by simp [c]
  let D := ENNReal.ofReal (1-w)+ENNReal.ofReal w*slabFactor ν y
  have he : ∫⁻ p, categoricalWeight y p ∂spikeSlab w ν = c*D := lintegral_spikeSlab_eq w ν y
  have hD : D ≠ 0 := fun hD => by
    rw [he,hD,mul_zero] at hz
    exact hz.1.ne' rfl
  have hD' : D ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.2.ne⟩
  have hw : 1-slabWeight w ν y = ENNReal.ofReal (1-w)/D := by
    refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.2.ne) hD) ?_
    change 1 = _/D+_/D
    rw [ENNReal.div_add_div_same,ENNReal.div_self hD hD']
  have hd : ∫⁻ p in U, categoricalWeight y p ∂Measure.dirac fairSplit = c*Measure.dirac fairSplit U := by
    rw [← lintegral_indicator hU,lintegral_dirac' _ ((measurable_categoricalWeight y).indicator hU),
      Measure.dirac_apply' _ hU]
    by_cases hx : fairSplit ∈ U
    · rw [indicator_of_mem hx,indicator_of_mem hx,fair_weight_eq]
      simp [c]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]
  rw [splitUpdate,weightedUpdate_apply hz hU,he,spikeSlab,Measure.restrict_add,Measure.restrict_smul,Measure.restrict_smul,
    lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,hd,hν,lintegral_categoricalWeight_eq,hw,slabWeight]
  change (ENNReal.ofReal (1-w) • (c*Measure.dirac fairSplit U)+ENNReal.ofReal w • (splitUpdate ν y U*(c*slabFactor ν y)))/
    (c*D) = ENNReal.ofReal (1-w)/D*Measure.dirac fairSplit U+ENNReal.ofReal w*slabFactor ν y/D*splitUpdate ν y U
  have h₂ : ENNReal.ofReal (1-w) • (c*Measure.dirac fairSplit U)+ENNReal.ofReal w • (splitUpdate ν y U*(c*slabFactor ν y)) =
      c*(ENNReal.ofReal (1-w)*Measure.dirac fairSplit U+ENNReal.ofReal w*slabFactor ν y*splitUpdate ν y U) := by
    simp only [smul_eq_mul]
    ring
  rw [h₂,ENNReal.mul_div_mul_left _ _ hc hc',ENNReal.add_div]
  simp only [div_eq_mul_inv]
  ring

theorem slabWeight_le_one (w : ℝ) (ν : Measure (Bool → ℝ)) (y : List Bool) : slabWeight w ν y ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul];exact le_add_self)

omit [IsProbabilityMeasure ν] in
/-- The slab probability is at most the root of the prior odds times the Bayes factor. -/
theorem slabWeight_le (w : ℝ) (y : List Bool) :
    slabWeight w ν y ≤ (ENNReal.ofReal w/ENNReal.ofReal (1-w)*slabFactor ν y)^(1/2:ℝ) := by
  let x := ENNReal.ofReal w/ENNReal.ofReal (1-w)*slabFactor ν y
  have h₁ : slabWeight w ν y ≤ x := by
    refine (ENNReal.div_le_div_left le_self_add _).trans_eq ?_
    simp only [x,div_eq_mul_inv]
    ring
  change slabWeight w ν y ≤ x^(1/2:ℝ)
  rcases le_total x 1 with hx | hx
  · exact h₁.trans (by simpa using ENNReal.rpow_le_rpow_of_exponent_ge hx (show (1/2:ℝ) ≤ 1 by norm_num))
  · exact (slabWeight_le_one w ν y).trans (ENNReal.one_le_rpow hx (by norm_num))

/-- The spike probability is at most the inverse of the prior weight times the Bayes factor. -/
theorem one_sub_slabWeight_le (h₀ : 0 < w) (h : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1)
    (y : List Bool) :
    1-slabWeight w ν y ≤ (ENNReal.ofReal w*slabFactor ν y)⁻¹ := by
  have hT := slabFactor_mem_Ioo_zero h y
  let a := ENNReal.ofReal w*slabFactor ν y
  have ha : a ≠ 0 := (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h₀).ne' hT.1.ne').ne'
  have ha' : a ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT.2.ne
  let D := ENNReal.ofReal (1-w)+a
  have hD : D ≠ 0 := fun hD => ha (add_eq_zero.mp hD).2
  have hD' : D ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ha'⟩
  have hw : 1-slabWeight w ν y = ENNReal.ofReal (1-w)/D := by
    refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top ha' hD) ?_
    change 1 = _/D+a/D
    rw [ENNReal.div_add_div_same,ENNReal.div_self hD hD']
  rw [hw]
  calc _ ≤ 1/a := ENNReal.div_le_div (ENNReal.ofReal_le_one.mpr (by linarith)) le_add_self
    _ = _ := one_div _

variable {n : ℕ}

/-- The likelihood ratio of a split against the fair split along one path. -/
def fairRatio (x : ℕ → Bool) (l : List Bool) (p : Bool → ℝ) : ℝ≥0∞ :=
  if pathNode x l.length = l then ENNReal.ofReal (2*p (x l.length)) else 1

theorem fairRatio_product_eq (x : TreeData n) (l : List Bool) (p : Bool → ℝ) :
    ∏ i, fairRatio (x i) l p = 2^(routedLabels x l).length*categoricalWeight (routedLabels x l) p := by
  have h₁ : ∏ i, fairRatio (x i) l p = categoricalWeight (routedLabels x l) fun b => 2*p b := by
    rw [← prod_eq_categoricalWeight]
    rfl
  rw [h₁]
  induction routedLabels x l with
  | nil => simp [categoricalWeight]
  | cons b y ih =>
    have h (q : Bool → ℝ) : categoricalWeight (b::y) q = ENNReal.ofReal (q b)*categoricalWeight y q := by
      simp [categoricalWeight]
    rw [h,h,ih,List.length_cons,pow_succ',ENNReal.ofReal_mul two_pos.le,ENNReal.ofReal_ofNat]
    ring

theorem fairRatio_measurable (l : List Bool) : Measurable fun q : (ℕ → Bool) × (Bool → ℝ) => fairRatio q.1 l q.2 := by
  have h₁ : MeasurableSet {x : ℕ → Bool | pathNode x l.length = l} := measurableSet_binaryCell l
  refine Measurable.ite (measurable_fst h₁) ?_ measurable_const
  have h₂ : Measurable fun q : (ℕ → Bool) × (Bool → ℝ) => q.2 (q.1 l.length) := by
    have h₃ : Measurable fun q : (Bool → ℝ) × Bool => q.1 q.2 :=
      measurable_from_prod_countable_left fun b => measurable_pi_apply b
    exact h₃.comp (measurable_snd.prodMk ((measurable_pi_apply _).comp measurable_fst))
  exact (h₂.const_mul 2).ennreal_ofReal

end NonparametricBayes
