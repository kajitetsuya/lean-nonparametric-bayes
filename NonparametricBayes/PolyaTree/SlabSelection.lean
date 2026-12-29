/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeSplit
public import NonparametricBayes.Contraction.Product

/-! # The expected slab probability
Castillo and Mismer, arXiv:1911.12106v2, Lemma 8, PDF pp. 32–33. The expected posterior probability of the slab is at most the root of its prior odds times an exponential of the squared difference between the masses of the two children. The bound holds for every slab law in the interior and every sampling law that gives positive mass to both children, so no expansion of the likelihood and no smoothness are used.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal
namespace NonparametricBayes

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {l : List Bool}

/-- The mass of a child of a node. -/
def childMass (P : Measure (ℕ → Bool)) (l : List Bool) (b : Bool) : ℝ := P.real {x | pathNode x l.length = l ∧ x l.length = b}

theorem measurableSet_setOf_and_eq_pathNode (l : List Bool) (b : Bool) :
    MeasurableSet {x : ℕ → Bool | pathNode x l.length = l ∧ x l.length = b} :=
  (measurableSet_binaryCell l).inter (measurableSet_eq_fun (measurable_pi_apply l.length) measurable_const)

omit [IsProbabilityMeasure P] in
/-- A function of the label at a node, extended by one outside the node, has a simple integral. -/
theorem child_integral_eq (P : Measure (ℕ → Bool)) (l : List Bool) (q : Bool → ℝ≥0∞) :
    ∫⁻ x, (if pathNode x l.length = l then q (x l.length) else 1) ∂P =
      P (binaryCell l)ᶜ+∑ b, q b*P {x | pathNode x l.length = l ∧ x l.length = b} := by
  have h₁ (x : ℕ → Bool) : (if pathNode x l.length = l then q (x l.length) else 1) =
      (binaryCell l)ᶜ.indicator 1 x+∑ b, q b*{x | pathNode x l.length = l ∧ x l.length = b}.indicator 1 x := by
    by_cases hx : pathNode x l.length = l
    · have h₂ : x ∉ (binaryCell l)ᶜ := not_not.mpr hx
      rw [ite_eq_left hx,indicator_of_notMem h₂,zero_add,Fintype.sum_bool]
      cases h₃ : x l.length <;> simp [indicator,hx,h₃]
    · have h₂ : x ∈ (binaryCell l)ᶜ := hx
      rw [ite_eq_right hx,indicator_of_mem h₂]
      simp [indicator,hx]
  simp_rw [h₁]
  have hm (b : Bool) : Measurable fun x => q b*{x : ℕ → Bool | pathNode x l.length = l ∧ x l.length = b}.indicator 1 x :=
    (measurable_one.indicator (measurableSet_setOf_and_eq_pathNode l b)).const_mul _
  rw [lintegral_add_left (measurable_one.indicator (measurableSet_binaryCell l).compl),
    lintegral_indicator_one (measurableSet_binaryCell l).compl,lintegral_finsetSum _ fun b _ => hm b]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_setOf_and_eq_pathNode l b)),
      lintegral_indicator_one (measurableSet_setOf_and_eq_pathNode l b)]

theorem measureReal_compl_binaryCell_eq_one (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    (l : List Bool) :
    P.real (binaryCell l)ᶜ+(childMass P l true+childMass P l false) = 1 := by
  have h := child_integral_eq P l fun _ => 1
  simp only [ite_self,lintegral_const,measure_univ,mul_one,one_mul,Fintype.sum_bool] at h
  have h₁ := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h₁
  exact h₁.symm

/-- The density of the sampling law against the law with a fair split at the node. -/
def trueRatio (P : Measure (ℕ → Bool)) (l : List Bool) (b : Bool) : ℝ :=
  2*childMass P l b/(childMass P l true+childMass P l false)

omit [IsProbabilityMeasure P] in
theorem trueRatio_pos (h : ∀ b, 0 < childMass P l b) (b : Bool) : 0 < trueRatio P l b := by
  have h₁ := h true
  have h₂ := h false
  have h₃ := h b
  unfold trueRatio
  positivity

/-- The mean of the likelihood ratio of a split over the true ratio is one. -/
theorem fair_quotient_eq_one (h : ∀ b, 0 < childMass P l b) {p : Bool → ℝ} (hp : ∀ i, 0 < p i)
    (hp₁ : ∑ i, p i = 1) :
    ∫⁻ x, (if pathNode x l.length = l then ENNReal.ofReal (2*p (x l.length)/trueRatio P l (x l.length)) else 1) ∂P = 1 := by
  rw [child_integral_eq P l fun b => ENNReal.ofReal (2*p b/trueRatio P l b)]
  have h₁ (b : Bool) : P {x | pathNode x l.length = l ∧ x l.length = b} = ENNReal.ofReal (childMass P l b) :=
    (ofReal_measureReal).symm
  have h₀ : P (binaryCell l)ᶜ = ENNReal.ofReal (P.real (binaryCell l)ᶜ) := (ofReal_measureReal).symm
  have h₂ (b : Bool) : 0 ≤ 2*p b/trueRatio P l b := div_nonneg (mul_nonneg two_pos.le (hp b).le) (trueRatio_pos h b).le
  simp_rw [h₁]
  rw [h₀,Fintype.sum_bool,← ENNReal.ofReal_mul (h₂ _),← ENNReal.ofReal_mul (h₂ _),
    ← ENNReal.ofReal_add (mul_nonneg (h₂ _) (h _).le) (mul_nonneg (h₂ _) (h _).le),
    ← ENNReal.ofReal_add measureReal_nonneg (add_nonneg (mul_nonneg (h₂ _) (h _).le) (mul_nonneg (h₂ _) (h _).le))]
  rw [Fintype.sum_bool] at hp₁
  have ht := h true
  have hf := h false
  have hc := measureReal_compl_binaryCell_eq_one P l
  have h₃ : 2*p true/trueRatio P l true*childMass P l true+2*p false/trueRatio P l false*childMass P l false =
      (p true+p false)*(childMass P l true+childMass P l false) := by
    unfold trueRatio
    field_simp
  rw [h₃,hp₁,one_mul,hc,ENNReal.ofReal_one]

/-- The mean of the true ratio. -/
theorem lintegral_trueRatio_le (h : ∀ b, 0 < childMass P l b) :
    ∫⁻ x, (if pathNode x l.length = l then ENNReal.ofReal (trueRatio P l (x l.length)) else 1) ∂P ≤
      ENNReal.ofReal (exp ((childMass P l true-childMass P l false)^2/(childMass P l true+childMass P l false))) := by
  rw [child_integral_eq P l fun b => ENNReal.ofReal (trueRatio P l b)]
  have h₁ (b : Bool) : P {x | pathNode x l.length = l ∧ x l.length = b} = ENNReal.ofReal (childMass P l b) :=
    (ofReal_measureReal).symm
  have h₀ : P (binaryCell l)ᶜ = ENNReal.ofReal (P.real (binaryCell l)ᶜ) := (ofReal_measureReal).symm
  have h₂ (b : Bool) : 0 ≤ trueRatio P l b := (trueRatio_pos h b).le
  simp_rw [h₁]
  rw [h₀,Fintype.sum_bool,← ENNReal.ofReal_mul (h₂ _),← ENNReal.ofReal_mul (h₂ _),
    ← ENNReal.ofReal_add (mul_nonneg (h₂ _) (h _).le) (mul_nonneg (h₂ _) (h _).le),
    ← ENNReal.ofReal_add measureReal_nonneg (add_nonneg (mul_nonneg (h₂ _) (h _).le) (mul_nonneg (h₂ _) (h _).le))]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (add_one_le_exp _))
  have ht := h true
  have hf := h false
  have hc : P.real (binaryCell l)ᶜ =
      1-(childMass P l true+childMass P l false) := by linarith
                                                         [measureReal_compl_binaryCell_eq_one P l]
  rw [hc]
  unfold trueRatio
  field_simp
  ring

/-- The expected posterior probability of the slab. -/
theorem slab_expectation_le (h : ∀ b, 0 < childMass P l b) (w : ℝ) {ν : Measure (Bool → ℝ)}
    [IsProbabilityMeasure ν]
    (hν : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) (n : ℕ) :
    ∫⁻ y, slabWeight w ν (routedLabels y l) ∂Measure.pi (fun _ : Fin n => P) ≤
      (ENNReal.ofReal w/ENNReal.ofReal (1-w))^(1/2:ℝ)*ENNReal.ofReal
        (exp (n*((childMass P l true-childMass P l false)^2/(2*(childMass P l true+childMass P l false))))) := by
  let g := fun x : ℕ → Bool => if pathNode x l.length = l then ENNReal.ofReal (trueRatio P l (x l.length)) else 1
  let f := fun q : (ℕ → Bool) × (Bool → ℝ) =>
    if pathNode q.1 l.length = l then ENNReal.ofReal (2*q.2 (q.1 l.length)/trueRatio P l (q.1 l.length)) else 1
  let H := fun y : TreeData n => ∏ i, g (y i)
  let F := fun y : TreeData n => ∫⁻ p, ∏ i, f (y i,p) ∂ν
  have hx : Measurable fun x : ℕ → Bool => trueRatio P l (x l.length) :=
    (measurable_of_countable (trueRatio P l)).comp (measurable_pi_apply _)
  have hg : Measurable g := Measurable.ite (measurableSet_binaryCell l) hx.ennreal_ofReal measurable_const
  have hq : Measurable fun q : (ℕ → Bool) × (Bool → ℝ) => q.2 (q.1 l.length) := by
    have h₃ : Measurable fun q : (Bool → ℝ) × Bool => q.1 q.2 :=
      measurable_from_prod_countable_left fun b => measurable_pi_apply b
    exact h₃.comp (measurable_snd.prodMk ((measurable_pi_apply _).comp measurable_fst))
  have hf : Measurable f := Measurable.ite (measurable_fst (measurableSet_binaryCell l))
    (((hq.const_mul 2).div (hx.comp measurable_fst)).ennreal_ofReal) measurable_const
  have hH : Measurable H := Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)
  have hf₂ : Measurable (Function.uncurry fun (y : TreeData n) (p : Bool → ℝ) => ∏ i, f (y i,p)) :=
    Finset.measurable_prod _ fun i _ => hf.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable F := hf₂.lintegral_prod_right
  have h₁ (y : TreeData n) : slabFactor ν (routedLabels y l) = F y*H y := by
    rw [slabFactor,← lintegral_const_mul _ (measurable_categoricalWeight _),
      ← lintegral_mul_const _ (show Measurable fun p => ∏ i, f (y i,p) from hf₂.comp measurable_prodMk_left)]
    refine lintegral_congr fun p => ?_
    rw [← fairRatio_product_eq]
    change _ = (∏ i, f (y i,p))*∏ i, g (y i)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [fairRatio,f,g]
    by_cases hc : pathNode (y i) l.length = l
    · have h₂ := trueRatio_pos h (y i l.length)
      rw [ite_eq_left hc,ite_eq_left hc,ite_eq_left hc,← ENNReal.ofReal_mul' h₂.le,div_mul_cancel₀ _ h₂.ne']
    · rw [ite_eq_right hc,ite_eq_right hc,ite_eq_right hc,one_mul]
  have h₂ : ∫⁻ y, F y ∂Measure.pi (fun _ : Fin n => P) = 1 := by
    rw [lintegral_lintegral_swap hf₂.aemeasurable]
    refine (lintegral_congr_ae (hν.mono fun p hp => ?_)).trans (by simp : ∫⁻ _, (1:ℝ≥0∞) ∂ν = 1)
    have h₃ := lintegral_pi_prod (P := fun _ : Fin n => P) (f := fun _ x => f (x,p))
      fun _ => hf.comp measurable_prodMk_right
    refine h₃.trans (Finset.prod_eq_one fun i _ => fair_quotient_eq_one h hp.1 hp.2)
  let e := (childMass P l true-childMass P l false)^2/(childMass P l true+childMass P l false)
  have h₃ : ∫⁻ y, H y ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal (exp (n*e)) := by
    have h₄ := lintegral_pi_prod (P := fun _ : Fin n => P) (f := fun _ => g) fun _ => hg
    refine h₄.trans_le ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,exp_natCast_mul,ENNReal.ofReal_pow (exp_pos _).le]
    exact pow_le_pow_left₀ zero_le (lintegral_trueRatio_le h) n
  have h₅ : ∫⁻ y, (F y*H y)^(1/2:ℝ) ∂Measure.pi (fun _ : Fin n => P) ≤ ENNReal.ofReal (exp (n*(e/2))) := by
    have h₆ := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.pi (fun _ : Fin n => P)) (Real.HolderConjugate.two_two)
      (hF.pow_const (1/2:ℝ)).aemeasurable (hH.pow_const (1/2:ℝ)).aemeasurable
    have h₇ (x : ℝ≥0∞) : (x^(1/2:ℝ))^(2:ℝ) = x := by
      rw [← ENNReal.rpow_mul]
      norm_num
    simp only [Pi.mul_apply,h₇,h₂,ENNReal.one_rpow,one_mul] at h₆
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0:ℝ) ≤ 1/2 by norm_num)]
    refine h₆.trans ((ENNReal.rpow_le_rpow h₃ (by norm_num)).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_pos (exp_pos _),← exp_mul]
    congr 2
    ring
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal w/ENNReal.ofReal (1-w))^(1/2:ℝ)*(F y*H y)^(1/2:ℝ) ∂Measure.pi (fun _ : Fin n => P) := by
        refine lintegral_mono fun y => (slabWeight_le w _).trans_eq ?_
        rw [h₁,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ = (ENNReal.ofReal w/ENNReal.ofReal (1-w))^(1/2:ℝ)*∫⁻ y, (F y*H y)^(1/2:ℝ) ∂Measure.pi (fun _ : Fin n => P) :=
        lintegral_const_mul _ ((hF.mul hH).pow_const _)
    _ ≤ _ := by
        refine mul_le_mul_right (h₅.trans_eq ?_) _
        simp only [e,div_div]
        rw [mul_comm (childMass P l true+childMass P l false)]

end NonparametricBayes
