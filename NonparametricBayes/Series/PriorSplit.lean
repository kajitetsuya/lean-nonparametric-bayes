/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SequenceCharges

/-! # Low coordinate resolution and high coordinate moment budgets
Agapiou and Castillo, arXiv:2308.04916v3, Theorems 1–3, PDF pp. 7–10. The cut is arbitrary. A separate
cost on each high coordinate may be a weighted moment or an event.
The criterion concerns any measurable target dominated by these costs.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.HeavyTailedSeries

attribute [local instance] isMarkovKernel_observe isMarkovKernel_reverseLaw isMarkovKernel_dataLaw
    isMarkovKernel_productUpdate isProbabilityMeasure_scaleLaw

def Resolves (H : Measure ℝ) (t s g a r u : ℝ) : Prop :=
  2*a ≤ r ∧ ∃ (b z : ℝ) (W : Set ℝ), (a+b)^2/2+z+u ≤ r^2/8 ∧
    ENNReal.ofReal (exp (-z)) ≤ H W ∧ ∀ f ∈ W, |t*(s*f-g)| ≤ b

def spill (a g : ℝ) := {f : ℝ | 4*a^2*|g| ≤ |f|}

theorem measurableSet_spill (a g : ℝ) : MeasurableSet (spill a g) :=
  measurableSet_le measurable_const (by fun_prop)

variable {H : Measure ℝ} [IsProbabilityMeasure H] {t s g a b r u : ℝ}

theorem Resolves.lintegral_restrict_observe_le (h : Resolves H t s g a r u) :
    (∫⁻ y in good (t*g) a, ∫⁻ f, (miss t g r).indicator (1 : ℝ → ℝ≥0∞) f
      ∂reverseLaw (scaleLaw H s) t y ∂observe t g) ≤ ENNReal.ofReal (exp (-u)) := by
  obtain ⟨hr,d,z,W,hz,hm,hs⟩ := h
  simp_rw [lintegral_indicator_one (measurableSet_miss _ _ _)]
  refine le_trans (b := ∫⁻ _y in good (t*g) a, ENNReal.ofReal (exp (-u)) ∂observe t g)
    (setLIntegral_mono' (measurableSet_good _ _) fun y hy => scaled_head_le hy hr hz hm hs) ?_
  rw [setLIntegral_const]
  exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)

theorem spill_cost_le (ht : |t*s| ≤ b) (ha : 1 ≤ a) {G : ℝ → ℝ≥0∞} (hg : Measurable G)
    (hf : ∀ f, G f ≠ 0 → f ∈ spill a g) :
    (∫⁻ y in good (t*g) a, ∫⁻ f, G f ∂reverseLaw (scaleLaw H s) t y ∂observe t g) ≤
      (reserve H b)⁻¹ * (ENNReal.ofReal (exp 4) * ∫⁻ f, G f ∂scaleLaw H s) := by
  refine scaled_spill_le ht ha hg ?_
  intro f h
  rw [abs_mul,abs_mul,← mul_assoc,mul_comm (4*a^2) |t|,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf f h) (abs_nonneg t)

/-- The coordinate priors obtained by scaling the law `H` by `s i`. -/
def productPrior {I : Type*} (H : Measure ℝ) (s : I → ℝ) := fun i => scaleLaw H (s i)

theorem isProbabilityMeasure_productPrior {I : Type*} (H : Measure ℝ) [IsProbabilityMeasure H]
    (s : I → ℝ) (i) : IsProbabilityMeasure (productPrior H s i) := isProbabilityMeasure_scaleLaw H _

attribute [local instance] isProbabilityMeasure_productPrior

variable {I : Type*} [Countable I] {A : Set (I → ℝ)}
    {T S G : I → ℝ}

theorem frequency_split_le (hA : MeasurableSet A) (L : Set I) (a r : I → ℝ)
    (ha : ∀ i, 1 ≤ a i) (hl : ∀ i ∈ L, Resolves H (T i) (S i) (G i) (a i) (r i) u)
    (hh : ∀ i ∉ L, |T i*S i| ≤ b)
    (F : I → ℝ → ℝ≥0∞) (hm : ∀ i ∉ L, Measurable (F i))
    (hf : ∀ i ∉ L, ∀ f, F i f ≠ 0 → f ∈ spill (a i) (G i))
    (hc : ∀ f ∈ A, (∀ i ∈ L, |T i*(f i-G i)| ≤ r i) →
      1 ≤ ∑' i, if i ∈ L then 0 else F i (f i)) :
    (∫⁻ y, productUpdate (productPrior H S) T y A ∂dataLaw T G) ≤
      (∑' i, noiseCost (a i)) + ∑' i, if i ∈ L then ENNReal.ofReal (exp (-u))
        else (reserve H b)⁻¹ * (ENNReal.ofReal (exp 4) * ∫⁻ f, F i f ∂scaleLaw H (S i)) := by
  let U (i) := if i ∈ L then (miss (T i) (G i) (r i)).indicator (1 : ℝ → ℝ≥0∞) else F i
  have hU (i) : Measurable (U i) := by
    unfold U
    split
    · exact measurable_const.indicator (measurableSet_miss _ _ _)
    exact hm i ‹_›
  rw [← tsum_add]
  refine good_charge_le hA a (fun i => zero_le_one.trans (ha _)) U hU _ ?_ ?_
  · intro f h
    by_cases he : ∀ i ∈ L, |T i*(f i-G i)| ≤ r i
    · refine (hc f h he).trans (tsum_le_tsum fun i => ?_)
      by_cases hi : i ∈ L <;> simp [U,hi]
    push Not at he
    obtain ⟨i,hi,hf'⟩ := he
    have h' : f i ∈ miss (T i) (G i) (r i) := hf'
    exact le_trans (by simp [U,hi,h']) (le_tsum (f := fun j => U j (f j)) i)
  intro i
  by_cases hi : i ∈ L
  · simpa only [productPrior,U,ite_eq_left hi] using (hl _ hi).lintegral_restrict_observe_le
  simpa only [productPrior,U,ite_eq_right hi] using spill_cost_le (H := H) (hh _ hi) (ha i)
      (hm _ hi) (hf _ hi)

end NonparametricBayes.HeavyTailedSeries
