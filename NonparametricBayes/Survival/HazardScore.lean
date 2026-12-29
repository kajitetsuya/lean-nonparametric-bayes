/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Survival.HazardExpansion
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The score in the model with independent censoring
Castillo and van der Pas, arXiv:2005.02889v3, Section 2 and Section 8.1. The survival time has a hazard rate with respect to a σ-finite measure, and an independent censoring time has any law. The number of failures has the compensator given by the hazard rate and the time at risk. Hence the score of a bounded function has mean zero, and its second moment is bounded by the square of the supremum norm, with an explicit constant.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.HazardScore
open HazardExpansion

/-- The law F has the hazard rate l with respect to ν. -/
def HasHazard (F ν : Measure ℝ) (l : ℝ → ℝ) : Prop := F = ν.withDensity fun x => ENNReal.ofReal (l x)*F (Ici x)

/-- The observation of a survival time t and a censoring time c. -/
def observe (p : ℝ × ℝ) : ℝ × Bool := (min p.1 p.2,decide (p.1 ≤ p.2))

theorem measurable_observe : Measurable observe := (measurable_fst.min measurable_snd).prodMk (measurable_to_bool (by
  have e : (fun p : ℝ × ℝ => decide (p.1 ≤ p.2)) ⁻¹' {true} = {p | p.1 ≤ p.2} := by
    ext p
    simp
  rw [e]
  exact measurableSet_le measurable_fst measurable_snd))

/-- The law of an observation. -/
def dataLaw (F G : Measure ℝ) : Measure (ℝ × Bool) := (F.prod G).map observe

/-- The compensator of the failures of a law of observations. -/
def Compensated (P : Measure (ℝ × Bool)) (ν : Measure ℝ) (l : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ z, (if z.2 = true then g z.1 else 0) ∂P = ∫⁻ z, (∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*g x ∂ν) ∂P

theorem measurable_failure {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable fun z : ℝ × Bool => if z.2 = true then g z.1 else 0 :=
  Measurable.ite (measurable_snd (measurableSet_singleton true)) (hg.comp measurable_fst) measurable_const

theorem measurable_stopped {ν : Measure ℝ} (f : ℝ → ℝ≥0∞) : Measurable fun y : ℝ => ∫⁻ x in Iic y, f x ∂ν :=
  Monotone.measurable fun _ _ h => lintegral_mono_set (Iic_subset_Iic.mpr h)

theorem compensated {F G ν : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G] [SFinite ν] {l : ℝ → ℝ} (hl : Measurable l) (h : HasHazard F ν l) : Compensated (dataLaw F G) ν l := by
  intro g hg
  have mF : Measurable fun x : ℝ => F (Ici x) := Antitone.measurable fun _ _ h => measure_mono (Ici_subset_Ici.mpr h)
  have mG : Measurable fun x : ℝ => G (Ici x) := Antitone.measurable fun _ _ h => measure_mono (Ici_subset_Ici.mpr h)
  have ml : Measurable fun x => ENNReal.ofReal (l x) := hl.ennreal_ofReal
  have mf : Measurable fun x => ENNReal.ofReal (l x)*g x := ml.mul hg
  have e₁ : ∫⁻ z, (if z.2 = true then g z.1 else 0) ∂dataLaw F G = ∫⁻ x, g x*G (Ici x) ∂F := by
    have mo : Measurable fun p : ℝ × ℝ => if (observe p).2 = true then g (observe p).1 else 0 := (measurable_failure hg).comp measurable_observe
    rw [dataLaw,lintegral_map (measurable_failure hg) measurable_observe,lintegral_prod _ mo.aemeasurable]
    refine lintegral_congr fun x => ?_
    have e : ∀ c, (if (observe (x,c)).2 = true then g (observe (x,c)).1 else 0) = (Ici x).indicator (fun _ => g x) c := fun c => by
      by_cases hc : x ≤ c
      · simp [observe,hc]
      · simp [observe,hc]
    simp only [e]
    rw [lintegral_indicator measurableSet_Ici,setLIntegral_const]
  have e₂ : ∫⁻ z, (∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*g x ∂ν) ∂dataLaw F G = ∫⁻ x, ENNReal.ofReal (l x)*g x*(F (Ici x)*G (Ici x)) ∂ν := by
    have ms : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ≤ min q.1.1 q.1.2} := measurableSet_le measurable_snd ((measurable_fst.comp measurable_fst).min (measurable_snd.comp measurable_fst))
    have mk : Measurable fun q : (ℝ × ℝ) × ℝ => {q : (ℝ × ℝ) × ℝ | q.2 ≤ min q.1.1 q.1.2}.indicator (fun q => ENNReal.ofReal (l q.2)*g q.2) q := (mf.comp measurable_snd).indicator ms
    have mo : Measurable fun z : ℝ × Bool => ∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*g x ∂ν := (measurable_stopped fun x => ENNReal.ofReal (l x)*g x).comp measurable_fst
    rw [dataLaw,lintegral_map mo measurable_observe]
    have e : ∀ p : ℝ × ℝ, ∫⁻ x in Iic (observe p).1, ENNReal.ofReal (l x)*g x ∂ν = ∫⁻ x, {q : (ℝ × ℝ) × ℝ | q.2 ≤ min q.1.1 q.1.2}.indicator (fun q => ENNReal.ofReal (l q.2)*g q.2) (p,x) ∂ν := fun p => by
      rw [← lintegral_indicator measurableSet_Iic]
      rfl
    simp only [e]
    rw [lintegral_lintegral_swap mk.aemeasurable]
    refine lintegral_congr fun x => ?_
    have e' : ∀ p : ℝ × ℝ, {q : (ℝ × ℝ) × ℝ | q.2 ≤ min q.1.1 q.1.2}.indicator (fun q => ENNReal.ofReal (l q.2)*g q.2) (p,x) = (Ici x ×ˢ Ici x).indicator (fun _ => ENNReal.ofReal (l x)*g x) p := fun p => by
      by_cases hp : x ≤ min p.1 p.2
      · rw [indicator_of_mem (s := {q : (ℝ × ℝ) × ℝ | q.2 ≤ min q.1.1 q.1.2}) hp,indicator_of_mem (s := Ici x ×ˢ Ici x) (le_min_iff.mp hp)]
      · rw [indicator_of_notMem (s := {q : (ℝ × ℝ) × ℝ | q.2 ≤ min q.1.1 q.1.2}) hp,indicator_of_notMem (s := Ici x ×ˢ Ici x) fun h' => hp (le_min_iff.mpr h')]
    simp only [e']
    rw [lintegral_indicator (measurableSet_Ici.prod measurableSet_Ici),setLIntegral_const,Measure.prod_prod]
  rw [e₁,e₂]
  conv_lhs => rw [h]
  have m₁ : Measurable fun x => ENNReal.ofReal (l x)*F (Ici x) := ml.mul mF
  have m₂ : Measurable fun x => g x*G (Ici x) := hg.mul mG
  rw [lintegral_withDensity_eq_lintegral_mul _ m₁ m₂]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  ring

variable {P : Measure (ℝ × Bool)} {ν : Measure ℝ} {l h : ℝ → ℝ} {B : ℝ}

/-- The score of one observation. -/
def term (ν : Measure ℝ) (l h : ℝ → ℝ) (z : ℝ × Bool) : ℝ := (if z.2 = true then h z.1 else 0)-∫ x in Iic z.1, l x*h x ∂ν

theorem stopped_eq [SFinite ν] (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hp : ∀ x, 0 ≤ l x) (y : ℝ) :
    ∫ x in Iic y, l x*h x ∂ν = (∫⁻ x in Iic y, ENNReal.ofReal (l x)*ENNReal.ofReal (h x) ∂ν).toReal-(∫⁻ x in Iic y, ENNReal.ofReal (l x)*ENNReal.ofReal (-h x) ∂ν).toReal := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrable_mul hl hh hB).integrableOn]
  simp only [← mul_neg,ENNReal.ofReal_mul (hp _)]

theorem measurable_term [SFinite ν] (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hp : ∀ x, 0 ≤ l x) : Measurable (term ν l h) := by
  have m₁ : Measurable fun z : ℝ × Bool => if z.2 = true then h z.1 else 0 := Measurable.ite (measurable_snd (measurableSet_singleton true)) (hh.comp measurable_fst) measurable_const
  have m₂ : Measurable fun y : ℝ => ∫ x in Iic y, l x*h x ∂ν := by
    simp only [stopped_eq hl hh hB hp]
    exact (measurable_stopped fun x => ENNReal.ofReal (l x)*ENNReal.ofReal (h x)).ennreal_toReal.sub (measurable_stopped fun x => ENNReal.ofReal (l x)*ENNReal.ofReal (-h x)).ennreal_toReal
  exact m₁.sub (m₂.comp measurable_fst)

theorem term_le (hl : Integrable l ν) (hB : ∀ x, |h x| ≤ B) (hp : ∀ x, 0 ≤ l x) (z : ℝ × Bool) :
    |term ν l h z| ≤ B*(1+∫ x, l x ∂ν) := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h₁ : |if z.2 = true then h z.1 else 0| ≤ B := by
    split_ifs
    · exact hB _
    · rwa [abs_zero]
  have h₂ : |∫ x in Iic z.1, l x*h x ∂ν| ≤ B*∫ x, l x ∂ν := by
    have h₃ : ‖∫ x in Iic z.1, l x*h x ∂ν‖ ≤ ∫ x in Iic z.1, B*l x ∂ν := norm_integral_le_of_norm_le (hl.const_mul B).integrableOn (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp x),mul_comm]
      exact mul_le_mul_of_nonneg_right (hB x) (hp x))
    refine h₃.trans ?_
    rw [← integral_const_mul]
    exact setIntegral_le_integral (hl.const_mul B) (Filter.Eventually.of_forall fun x => mul_nonneg hB₀ (hp x))
  calc |term ν l h z| ≤ |if z.2 = true then h z.1 else 0|+|∫ x in Iic z.1, l x*h x ∂ν| := abs_sub _ _
    _ ≤ B+B*∫ x, l x ∂ν := add_le_add h₁ h₂
    _ = _ := by ring

/-- The score has mean zero. -/
theorem integral_term [IsProbabilityMeasure P] [SFinite ν] (hP : Compensated P ν l) (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hp : ∀ x, 0 ≤ l x) : ∫ z, term ν l h z ∂P = 0 := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  -- the claim for each of the two signs
  have key {g : ℝ → ℝ} (hg : Measurable g) (hgB : ∀ x, g x ≤ B) : Integrable (fun z : ℝ × Bool => (if z.2 = true then ENNReal.ofReal (g z.1) else 0).toReal) P ∧ Integrable (fun z : ℝ × Bool => (∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*ENNReal.ofReal (g x) ∂ν).toReal) P ∧
      ∫ z, (if z.2 = true then ENNReal.ofReal (g z.1) else 0).toReal ∂P = ∫ z, (∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*ENNReal.ofReal (g x) ∂ν).toReal ∂P := by
    have m₁ := measurable_failure hg.ennreal_ofReal
    have m₂ : Measurable fun z : ℝ × Bool => ∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*ENNReal.ofReal (g x) ∂ν := (measurable_stopped fun x => ENNReal.ofReal (l x)*ENNReal.ofReal (g x)).comp measurable_fst
    have f₁ : ∫⁻ z : ℝ × Bool, (if z.2 = true then ENNReal.ofReal (g z.1) else 0) ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) ?_
      calc ∫⁻ z : ℝ × Bool, (if z.2 = true then ENNReal.ofReal (g z.1) else 0) ∂P ≤ ∫⁻ _, ENNReal.ofReal B ∂P := lintegral_mono fun z => by
            split_ifs
            · exact ENNReal.ofReal_le_ofReal (hgB _)
            · exact zero_le
        _ = _ := by rw [lintegral_const,measure_univ,mul_one]
    have e := hP _ hg.ennreal_ofReal
    have f₂ : ∫⁻ z : ℝ × Bool, (∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*ENNReal.ofReal (g x) ∂ν) ∂P ≠ ⊤ := e ▸ f₁
    refine ⟨integrable_toReal_of_lintegral_ne_top m₁.aemeasurable f₁,integrable_toReal_of_lintegral_ne_top m₂.aemeasurable f₂,?_⟩
    rw [integral_toReal m₁.aemeasurable (ae_lt_top m₁ f₁),integral_toReal m₂.aemeasurable (ae_lt_top m₂ f₂),e]
  obtain ⟨a₁,a₂,a₃⟩ := key hh fun x => (le_abs_self _).trans (hB x)
  obtain ⟨b₁,b₂,b₃⟩ := key (g := fun x => -h x) hh.neg fun x => (neg_le_abs _).trans (hB x)
  have e : ∀ z : ℝ × Bool, term ν l h z = ((if z.2 = true then ENNReal.ofReal (h z.1) else 0).toReal-(∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*ENNReal.ofReal (h x) ∂ν).toReal)-((if z.2 = true then ENNReal.ofReal (-h z.1) else 0).toReal-(∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*ENNReal.ofReal (-h x) ∂ν).toReal) := fun z => by
    rw [term,stopped_eq hl hh hB hp]
    split_ifs
    · rw [ENNReal.toReal_ofReal',ENNReal.toReal_ofReal']
      have := max_zero_sub_eq_self (h z.1)
      rw [max_comm,max_comm (-h z.1)] at *
      linarith
    · simp only [ENNReal.toReal_zero]
      ring
  simp only [e]
  have c₁ : Integrable (fun z : ℝ × Bool => (if z.2 = true then ENNReal.ofReal (h z.1) else 0).toReal-(∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*ENNReal.ofReal (h x) ∂ν).toReal) P := a₁.sub a₂
  have c₂ : Integrable (fun z : ℝ × Bool => (if z.2 = true then ENNReal.ofReal (-h z.1) else 0).toReal-(∫⁻ x in Iic z.1, ENNReal.ofReal (l x)*ENNReal.ofReal (-h x) ∂ν).toReal) P := b₁.sub b₂
  rw [integral_sub c₁ c₂,integral_sub a₁ a₂,integral_sub b₁ b₂,a₃,sub_self,zero_sub,neg_eq_zero,sub_eq_zero]
  exact b₃

theorem scoreAt_eq {n : ℕ} (d : Fin n → ℝ × Bool) : scoreAt ν l d h = (∑ i, term ν l h (d i))/√(n : ℝ) := rfl

/-- The second moment of the score of n independent observations. -/
theorem score_square_le [IsProbabilityMeasure P] [SFinite ν] (hP : Compensated P ν l)
    (hl : Integrable l ν) (hh : Measurable h) (hB : ∀ x, |h x| ≤ B) (hp : ∀ x, 0 ≤ l x) (n : ℕ) :
    ∫ d, scoreAt ν l d h^2 ∂Measure.pi (fun _ : Fin n => P) ≤ (B*(1+∫ x, l x ∂ν))^2 := by
  have ht := measurable_term (ν := ν) hl hh hB hp
  have hb := term_le (ν := ν) hl hB hp
  have hL : MemLp (term ν l h) 2 P := MemLp.of_bound ht.aestronglyMeasurable (B*(1+∫ x, l x ∂ν)) (Filter.Eventually.of_forall hb)
  have h₀ := integral_term hP hl hh hB hp
  have hV : Var[term ν l h; P] ≤ (B*(1+∫ x, l x ∂ν))^2 := by
    rw [variance_of_integral_eq_zero ht.aemeasurable h₀]
    have := integral_mono (μ := P) hL.integrable_sq (integrable_const ((B*(1+∫ x, l x ∂ν))^2)) fun z => by
      change term ν l h z^2 ≤ (B*(1+∫ x, l x ∂ν))^2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
    simpa using this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [scoreAt_eq,Finset.univ_eq_empty,Finset.sum_empty,zero_div]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,integral_zero]
    exact sq_nonneg _
  have hr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs := variance_sum_pi (μ := fun _ : Fin n => P) (X := fun _ => term ν l h) fun _ => hL
  have m₁ (i : Fin n) : Measurable fun d : Fin n → ℝ × Bool => term ν l h (d i) := ht.comp (measurable_pi_apply i)
  have mS : Measurable (∑ i : Fin n, fun d : Fin n → ℝ × Bool => term ν l h (d i)) := by
    have e : (∑ i : Fin n, fun d : Fin n → ℝ × Bool => term ν l h (d i)) = fun d => ∑ i, term ν l h (d i) := by
      funext d
      exact Finset.sum_apply _ _ _
    rw [e]
    exact Finset.measurable_fun_sum _ fun i _ => m₁ i
  have hi (i : Fin n) : Integrable (fun d : Fin n → ℝ × Bool => term ν l h (d i)) (Measure.pi fun _ : Fin n => P) := Integrable.of_bound (m₁ i).aestronglyMeasurable (B*(1+∫ x, l x ∂ν)) (Filter.Eventually.of_forall fun d => hb (d i))
  have h₁ : ∫ d, (∑ i : Fin n, fun d : Fin n → ℝ × Bool => term ν l h (d i)) d ∂Measure.pi (fun _ : Fin n => P) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h₂ := integral_map (μ := Measure.pi fun _ : Fin n => P) (measurable_pi_apply i).aemeasurable (f := term ν l h) ht.aestronglyMeasurable
    rw [← h₂]
    have h₃ : (Measure.pi fun _ : Fin n => P).map (fun d => d i) = P := (measurePreserving_eval (fun _ : Fin n => P) i).map_eq
    rw [h₃,h₀]
  rw [variance_of_integral_eq_zero mS.aemeasurable h₁] at hs
  simp only [Finset.sum_apply] at hs
  simp only [scoreAt_eq,div_pow,Real.sq_sqrt hr.le]
  rw [integral_div,hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hr.ne']
  exact hV

end NonparametricBayes.HazardScore
end
