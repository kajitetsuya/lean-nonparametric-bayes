/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-! # Tests based on means of bounded functions
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 2, PDF p. 6–7. Hoeffding's inequality gives tests that separate two laws if the means of finitely many bounded functions differ. No entropy bound is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes.MeanTests

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {n : ℕ}

/-- The upper tail of a sum of bounded functions of independent observations. -/
theorem tail_le {T : X → ℝ} (hT : Measurable T) {B : ℝ} (hB₀ : 0 < B) (hB : ∀ x, abs (T x) ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real {x | n*t ≤ ∑ i, (T (x i)-∫ y, T y ∂P)} ≤ Real.exp (-(n*t^2/(2*B^2))) := by
  have h₁ : HasSubgaussianMGF (fun y => T y-∫ y, T y ∂P) ((‖B - -B‖₊/2)^2) P := hasSubgaussianMGF_of_mem_Icc hT.aemeasurable (ae_of_all _ fun x => abs_le.mp (hB x))
  have hm : Measurable fun y => T y-∫ y, T y ∂P := hT.sub_const _
  have h₂ (i : Fin n) : HasSubgaussianMGF (fun x : Fin n → X => T (x i)-∫ y, T y ∂P) ((‖B - -B‖₊/2)^2) (Measure.pi fun _ : Fin n => P) := by
    have h₃ := (measurePreserving_eval (fun _ : Fin n => P) i).map_eq
    refine HasSubgaussianMGF.of_map (Y := fun x : Fin n → X => x i) (X := fun y : X => T y-∫ y, T y ∂P) (measurable_pi_apply i).aemeasurable ?_
    rwa [h₃]
  have h₃ : iIndepFun (fun (i : Fin n) (x : Fin n → X) => T (x i)-∫ y, T y ∂P) (Measure.pi fun _ : Fin n => P) := iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ (y : X) => T y-∫ y, T y ∂P) fun _ => hm.aemeasurable
  have h₄ := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h₃ (s := Finset.univ) (fun i _ => h₂ i) (ε := n*t) (by positivity)
  refine h₄.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  have h₅ : ((‖B - -B‖₊/2)^2 : ℝ≥0) = (B^2 : ℝ) := by
    push_cast
    rw [Real.norm_eq_abs,abs_of_pos (by linarith)]
    ring
  rw [NNReal.coe_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h₅]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp

/-- The event that some sample mean is far from a given number. -/
def reject {m : ℕ} (T : Fin m → X → ℝ) (e : Fin m → ℝ) (t : ℝ) (n : ℕ) : Set (Fin n → X) := {x | ∃ j, n*t ≤ abs (∑ i, (T j (x i)-e j))}

theorem measurableSet_reject {m : ℕ} {T : Fin m → X → ℝ} (hT : ∀ j, Measurable (T j)) (e : Fin m → ℝ) (t : ℝ) (n : ℕ) : MeasurableSet (reject T e t n) := by
  unfold reject
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun j => measurableSet_le measurable_const ?_
  have h : Measurable fun x : Fin n → X => ∑ i, (T j (x i)-e j) := Finset.measurable_fun_sum _ fun i _ => ((hT j).comp (measurable_pi_apply i)).sub_const _
  exact continuous_abs.measurable.comp h

theorem two_sided_le {T : X → ℝ} (hT : Measurable T) {B : ℝ} (hB₀ : 0 < B) (hB : ∀ x, abs (T x) ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real {x | n*t ≤ abs (∑ i, (T (x i)-∫ y, T y ∂P))} ≤ 2*Real.exp (-(n*t^2/(2*B^2))) := by
  have h₁ := tail_le (P := P) (n := n) hT hB₀ hB ht
  have h₂ :=
      tail_le (P := P) (n := n) (T := fun x => -T x) hT.neg hB₀
        (fun x => by rw [abs_neg]; exact hB x) ht
  have h₃ : {x : Fin n → X | n*t ≤ abs (∑ i, (T (x i)-∫ y, T y ∂P))} ⊆ {x | n*t ≤ ∑ i, (T (x i)-∫ y, T y ∂P)} ∪ {x | n*t ≤ ∑ i, (-T (x i)-∫ y, -T y ∂P)} := fun x hx => by
    change n*t ≤ abs _ at hx
    rcases le_abs.mp hx with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change _ ≤ _
      rw [← Finset.sum_neg_distrib] at h
      refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [integral_neg]
      ring
  have h₄ := (measureReal_mono (μ := Measure.pi fun _ : Fin n => P) h₃).trans (measureReal_union_le _ _)
  linarith

/-- The error of the first kind. -/
theorem reject_le {m : ℕ} {T : Fin m → X → ℝ} (hT : ∀ j, Measurable (T j)) {B : ℝ} (hB₀ : 0 < B) (hB : ∀ j x, abs (T j x) ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => P).real (reject T (fun j => ∫ y, T j y ∂P) t n) ≤ 2*m*Real.exp (-(n*t^2/(2*B^2))) := by
  unfold reject
  simp only [ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun j _ => two_sided_le (hT j) hB₀ (hB j) ht).trans (le_of_eq ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The error of the second kind, when some mean differs by more than twice the threshold. -/
theorem accept_le {m : ℕ} {T : Fin m → X → ℝ} (hT : ∀ j, Measurable (T j)) {B : ℝ} (hB₀ : 0 < B) (hB : ∀ j x, abs (T j x) ≤ B) {t : ℝ} (ht : 0 ≤ t) {e : Fin m → ℝ} {j : Fin m} (h : 2*t < abs (∫ y, T j y ∂P-e j)) :
    (Measure.pi fun _ : Fin n => P).real (reject T e t n)ᶜ ≤ 2*Real.exp (-(n*t^2/(2*B^2))) := by
  refine (measureReal_mono fun x hx => ?_).trans (two_sided_le (hT j) hB₀ (hB j) ht)
  change n*t ≤ abs _
  have h₁ : abs (∑ i, (T j (x i)-e j)) < n*t := not_le.mp fun h => hx ⟨j,h⟩
  have h₂ : ∑ i, (T j (x i)-e j) = ∑ i, (T j (x i)-∫ y, T j y ∂P)+n*(∫ y, T j y ∂P-e j) := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have h₃ : (n : ℝ)*(2*t) ≤ abs (n*(∫ y, T j y ∂P-e j)) := by
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n)
  have h₄ := abs_sub_abs_le_abs_sub (n*(∫ y, T j y ∂P-e j)) (∑ i, (T j (x i)-e j))
  have h₅ : abs (n*(∫ y, T j y ∂P-e j)-∑ i, (T j (x i)-e j)) = abs (∑ i, (T j (x i)-∫ y, T j y ∂P)) := by
    rw [h₂,← abs_neg]
    congr 1
    ring
  linarith

end NonparametricBayes.MeanTests
end
