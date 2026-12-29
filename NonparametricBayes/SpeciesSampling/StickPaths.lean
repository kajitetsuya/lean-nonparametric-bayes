/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.StickSymmetry
public import NonparametricBayes.SpeciesSampling.PathWeights
public import NonparametricBayes.SpeciesSampling.TerminalSticks
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration

/-! # Label probabilities and changes of measure for independent sticks
GV (2017), the proofs of Theorems 14.33 and 14.37, pp. 466 and 469. For independent sticks, the probability of labels in order of appearance is a product of one factor for each break. A change of measure by such a product changes the laws of the first breaks and keeps the independence.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.SpeciesSampling

/-- The number of observations with labels larger than `l`. -/
def laterCount {n : ℕ} (c : Fin n → ℕ) (l : ℕ) : ℕ := ∑ k ∈ Finset.Ico (l+1) (height c), labelCount c k

/-- The factor of the break `l` in the probability of the labels. -/
def breakFactor {n : ℕ} (c : Fin n → ℕ) (l : ℕ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal x^(labelCount c l-1)*ENNReal.ofReal (1-x)^laterCount c l

theorem measurable_breakFactor {n : ℕ} (c : Fin n → ℕ) (l : ℕ) : Measurable (breakFactor c l) :=
  (measurable_id.ennreal_ofReal.pow_const _).mul ((measurable_const.sub measurable_id).ennreal_ofReal.pow_const _)

theorem prod_prod_pow (u : ℕ → ℝ≥0∞) (n : ℕ → ℕ) (K : ℕ) :
    ∏ k ∈ Finset.range K, (∏ l ∈ Finset.range k, u l)^n k = ∏ l ∈ Finset.range K, u l^∑ k ∈ Finset.Ico (l+1) K, n k := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih,Finset.Ico_self,Finset.sum_empty,pow_zero,mul_one,← Finset.prod_pow,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [← pow_add,Finset.sum_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hl))]

/-- The probability of the labels given the breaks. -/
theorem pathWeight_stick_eq {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Icc 0 1) (h : ∑' i, stickMass v i = 1)
    {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c) :
    pathWeight id (stickMass v) c = ∏ l ∈ Finset.range (height c), breakFactor c l (v l) := by
  have hr (k : ℕ) : ENNReal.ofReal (stickRemainder v k) = ∏ l ∈ Finset.range k, ENNReal.ofReal (1-v l) :=
    ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (hv i).2
  have hm (k : ℕ) : stickMass v k = ENNReal.ofReal (stickRemainder v k)*ENNReal.ofReal (v k) := ENNReal.ofReal_mul (stickRemainder_mem hv k).1
  rw [pathWeight_eq id (stickMass v) hc,← Finset.prod_mul_distrib]
  have h₁ (k : ℕ) (hk : k ∈ Finset.range (height c)) :
      id (stickMass v k)^(labelCount c k-1)*tailMass id (stickMass v) k = ENNReal.ofReal (v k)^(labelCount c k-1)*(∏ l ∈ Finset.range k, ENNReal.ofReal (1-v l))^labelCount c k := by
    have h₂ : labelCount c k = labelCount c k-1+1 := by have := labelCount_pos hc (Finset.mem_range.mp hk); omega
    rw [tailMass_eq_ofReal_stickRemainder hv h,id,hm,← hr]
    conv_rhs => rw [h₂]
    rw [mul_pow,pow_succ,Nat.add_sub_cancel]
    ring
  rw [Finset.prod_congr rfl h₁,Finset.prod_mul_distrib,prod_prod_pow,← Finset.prod_mul_distrib]
  rfl

variable {κ κ' : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (κ i)] [∀ i, IsProbabilityMeasure (κ' i)]

/-- The first `K` factors of `κ` replaced by those of `κ'`. -/
def replaceFirst (κ κ' : ℕ → Measure ℝ) (K l : ℕ) : Measure ℝ := if l < K then κ' l else κ l

instance isProbabilityMeasure_replaceFirst (K i : ℕ) :
    IsProbabilityMeasure (replaceFirst κ κ' K i) := by
  unfold replaceFirst
  split_ifs <;> infer_instance

omit [∀ i, IsProbabilityMeasure (κ i)] [∀ i, IsProbabilityMeasure (κ' i)] in
theorem replaceFirst_succ (K : ℕ) : replaceFirst κ κ' (K+1) = Function.update (replaceFirst κ κ' K) K (κ' K) := by
  funext l
  unfold replaceFirst
  by_cases h : l = K
  · subst h
    rw [Function.update_self,ite_eq_left (Nat.lt_succ_self l)]
  · rw [Function.update_of_ne h]
    have h₁ : l < K+1 ↔ l < K := by omega
    simp only [h₁]

/-- A product of functions of the first breaks changes the law of each of these breaks. -/
theorem lintegral_tilt {f : ℕ → ℝ → ℝ≥0∞} (hf : ∀ l, Measurable (f l)) {C : ℕ → ℝ≥0∞} {K : ℕ}
    (h : ∀ l < K, ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ x, f l x*g x ∂κ l = C l*∫⁻ x, g x ∂κ' l) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, (∏ l ∈ Finset.range K, f l (v l))*F v ∂Measure.infinitePi κ = (∏ l ∈ Finset.range K, C l)*∫⁻ v, F v ∂Measure.infinitePi (replaceFirst κ κ' K) := by
  induction K generalizing F with
  | zero =>
    have h₁ : replaceFirst κ κ' 0 = κ := funext fun l => ite_eq_right (Nat.not_lt_zero l)
    simp only [Finset.range_zero,Finset.prod_empty,one_mul,h₁]
  | succ K ih =>
    let η := replaceFirst κ κ' K
    have hη : η K = κ K := ite_eq_right (lt_irrefl K)
    have hfK : Measurable fun v : ℕ → ℝ => f K (v K)*F v := ((hf K).comp (measurable_pi_apply K)).mul hF
    have h₁ : ∫⁻ v, f K (v K)*F v ∂Measure.infinitePi η = C K*∫⁻ v, F v ∂Measure.infinitePi (replaceFirst κ κ' (K+1)) := by
      have hF' : Measurable fun p : (ℕ → ℝ) × ℝ => F (Function.update p.1 K p.2) := hF.comp (measurable_updateAt K)
      have h₂ : ∫⁻ v, F v ∂Measure.infinitePi (replaceFirst κ κ' (K+1)) = ∫⁻ v, F v ∂Measure.infinitePi (Function.update η K (κ' K)) := by
        congr 2
        exact replaceFirst_succ K
      rw [h₂,lintegral_update η K (κ' K) hF,lintegral_resample η K hfK,← lintegral_const_mul _ hF'.lintegral_prod_right']
      refine lintegral_congr fun v => ?_
      have h₃ : Measurable fun x : ℝ => F (Function.update v K x) := hF'.comp measurable_prodMk_left
      simp only [Function.update_self]
      rw [hη]
      exact h K (Nat.lt_succ_self K) _ h₃
    have h₂ := ih (fun l hl => h l (hl.trans (Nat.lt_succ_self K))) hfK
    rw [Finset.prod_range_succ,mul_assoc,← h₁,← h₂]
    refine lintegral_congr fun v => ?_
    rw [Finset.prod_range_succ,mul_assoc]

/-- The posterior law of the weights of independent sticks, up to the normalization. -/
theorem lintegral_pathWeight_stick (hκ : ∀ i, ∀ᵐ s ∂κ i, s ∈ Icc (0 : ℝ) 1) (h₁ : ∀ᵐ v ∂Measure.infinitePi κ, ∑' i, stickMass v i = 1) {n : ℕ} {c : Fin n → ℕ} (hc : IsPath c)
    {C : ℕ → ℝ≥0∞} (h : ∀ l < height c, ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ x, breakFactor c l x*g x ∂κ l = C l*∫⁻ x, g x ∂κ' l) {F : (ℕ → ℝ≥0∞) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, pathWeight id w c*F w ∂stickLaw κ = (∏ l ∈ Finset.range (height c), C l)*∫⁻ w, F w ∂stickLaw (replaceFirst κ κ' (height c)) := by
  have hm : Measurable fun w : ℕ → ℝ≥0∞ => pathWeight id w c*F w := (measurable_pathWeight measurable_id c).mul hF
  have hFs : Measurable fun v : ℕ → ℝ => F (stickMass v) := hF.comp measurable_stickMass
  unfold stickLaw
  rw [lintegral_map hm measurable_stickMass,lintegral_map hF measurable_stickMass,← lintegral_tilt (measurable_breakFactor c) h hFs]
  refine lintegral_congr_ae ?_
  filter_upwards [breaks_mem hκ,h₁] with v hv h₁
  rw [pathWeight_stick_eq hv h₁ hc]

theorem pathProbability_eq_prod_range_height (hκ : ∀ i, ∀ᵐ s ∂κ i, s ∈ Icc (0 : ℝ) 1)
    (h₁ : ∀ᵐ v ∂Measure.infinitePi κ, ∑' i, stickMass v i = 1) {n : ℕ} {c : Fin n → ℕ}
      (hc : IsPath c)
    {C : ℕ → ℝ≥0∞} (h : ∀ l < height c, ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ x, breakFactor c l x*g x ∂κ l = C l*∫⁻ x, g x ∂κ' l) :
    pathProbability (stickLaw κ) c = ∏ l ∈ Finset.range (height c), C l := by
  have h₂ := lintegral_pathWeight_stick hκ h₁ hc h (F := fun _ => 1) measurable_const
  simpa [pathProbability] using h₂

/-- Observed labels change independent sticks to independent sticks. -/
theorem weightPosterior_stick_eq (hκ : ∀ i, ∀ᵐ s ∂κ i, s ∈ Icc (0 : ℝ) 1)
    (h₁ : ∀ᵐ v ∂Measure.infinitePi κ, ∑' i, stickMass v i = 1) {n : ℕ} {c : Fin n → ℕ}
      (hc : IsPath c)
    {C : ℕ → ℝ≥0∞} (h₀ : ∀ l < height c, C l ≠ 0) (h : ∀ l < height c, ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ x, breakFactor c l x*g x ∂κ l = C l*∫⁻ x, g x ∂κ' l) :
    weightPosterior (stickLaw κ) c = stickLaw (replaceFirst κ κ' (height c)) := by
  have hu : ∀ᵐ w ∂stickLaw κ, ∑' i, w i = 1 := by
    refine (ae_map_iff measurable_stickMass.aemeasurable ?_).mpr h₁
    exact measurableSet_eq_fun (Measurable.tsum fun i => measurable_pi_apply i) measurable_const
  have hp : pathProbability (stickLaw κ) c ≠ ∞ := ((pathProbability_le hu c).trans_lt ENNReal.one_lt_top).ne
  have hC := pathProbability_eq_prod_range_height hκ h₁ hc h
  have hp₀ : pathProbability (stickLaw κ) c ≠ 0 := hC ▸ Finset.prod_ne_zero_iff.mpr fun l hl => h₀ l (Finset.mem_range.mp hl)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have h₂ := lintegral_weightPosterior (stickLaw κ) hp hF
  have h₃ := lintegral_pathWeight_stick hκ h₁ hc h hF
  rw [h₃,← hC] at h₂
  exact (ENNReal.mul_right_inj hp₀ hp).mp h₂

end NonparametricBayes.SpeciesSampling
