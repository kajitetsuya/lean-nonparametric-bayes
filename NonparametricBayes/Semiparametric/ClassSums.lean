/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.WeightedSums

/-! # Uniform bounds for a class with small norms and a small empirical process
Ray and van der Vaart, Annals of Statistics 48 (2020), proofs of Theorems 1 and 2, pp. 14–17 of the PDF. Suppose that a class of square integrable functions has small second moments and a uniformly small empirical process. Then its sums of squares are uniformly small, and so are its sums weighted by a bounded function, as long as the means of the weighted functions, and the products of the means of the functions and of the weight, are small. The bounds hold for a finite sample, and the exceptional set is jointly measurable in the sample and the parameter of the weight.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal
namespace NonparametricBayes.Thinning

open BoundedMeans

variable {E X T : Type*} [MeasurableSpace E] [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {f : T → X → ℝ} {κ : ℝ} {n : ℕ}

/-- The mean and the centered second moment of a function with a small second moment. -/
theorem center_split_le {f : X → ℝ} (hf : MemLp f 2 P) (h : ∫ x, f x^2 ∂P ≤ (κ/2)^2) :
    (∫ x, (f x-∫ y, f y ∂P)^2 ∂P)+(∫ x, f x ∂P)^2 ≤ (κ/2)^2 := by
  have h₂ := variance_eq_sub hf
  rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable] at h₂
  simp only [Pi.pow_apply] at h₂
  linarith

/-- The uniform bounds for the sums of squares and the weighted sums. -/
theorem exists_class_sums {ψ : E → X → ℝ} (hψ : Measurable (Function.uncurry ψ)) {B δ : ℝ}
    (hB : 0 < B) (hψ₁ : ∀ e x, |ψ e x| ≤ B) (hn : 0 < n)
    (hκ : 0 < κ) (hκδ : κ ≤ δ/9) (hκB : 33*B*κ ≤ δ/4) (hf₂ : ∀ t, MemLp (f t) 2 P)
    (h₁ : ∀ t, ∫ x, f t x^2 ∂P ≤ (κ/2)^2) : ∃ N : Set (E × (Fin n → X)), MeasurableSet N ∧
      (∀ e, (Measure.pi fun _ => P) {x | (e,x) ∈ N} ≤
        53*(Measure.pi fun _ : Fin n => P) {x | ¬ ∀ t, |∑ i, f t (x i)-n*∫ x, f t x ∂P| ≤ κ*√n}+ENNReal.ofReal (B^2/δ^2*κ^2)) ∧
      ∀ e x, (e,x) ∉ N → ∀ t, (∑ i, f t (x i)^2 ≤ δ^2*n) ∧
        (√n*|∫ x, ψ e x*f t x ∂P| ≤ 2*B*κ → √n*(abs (∫ x, f t x ∂P)*abs (∫ x, ψ e x ∂P)) ≤ 2*B*κ → |∑ i, ψ e (x i)*f t (x i)| ≤ δ*√n) := by
  have hn₀ : (0:ℝ) < n := by positivity
  have hr : 0 < √(n:ℝ) := sqrt_pos.mpr hn₀
  have hr₂ : √(n:ℝ)^2 = n := sq_sqrt hn₀.le
  have hδ : 0 < δ := by linarith
  set D := {x : Fin n → X | ¬ ∀ t, |∑ i, f t (x i)-n*∫ x, f t x ∂P| ≤ κ*√n}
  let m : T → ℝ := fun t => ∫ x, f t x ∂P
  let g : T → X → ℝ := fun t x => f t x-m t
  have hi (t : T) : Integrable (f t) P := (hf₂ t).integrable one_le_two
  have hv (t : T) : (∫ x, g t x^2 ∂P)+m t^2 ≤ (κ/2)^2 := center_split_le (hf₂ t) (h₁ t)
  have hv₀ (t : T) : 0 ≤ ∫ x, g t x^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hK : 0 < κ*√n := by positivity
  have hψ₂ (e : E) : Measurable (ψ e) := hψ.comp measurable_prodMk_left
  have hψ₃ (e : E) : Integrable (ψ e) P := Integrable.of_bound (hψ₂ e).aestronglyMeasurable B (ae_of_all _ (hψ₁ e))
  obtain ⟨N,hN,hN₁,hN₂⟩ :=
      exists_multiplier_sums (P := P) hψ hB hψ₁ hK
        (measurableSet_toMeasurable (Measure.pi fun _ => P) D).compl
  have hg (t : T) : SmallSums P (toMeasurable (Measure.pi fun _ => P) D)ᶜ (κ*√n) (g t) := by
    refine ⟨(hf₂ t).sub (memLp_const _),?_,?_,fun x hx => ?_⟩
    · change ∫ x, (f t x-m t) ∂P = 0
      rw [integral_sub (hi t) (integrable_const _),integral_const,probReal_univ,one_smul]
      exact sub_self _
    · have h₂ := mul_le_mul_of_nonneg_left (hv t) hn₀.le
      rw [mul_pow,hr₂]
      nlinarith [mul_nonneg hn₀.le (sq_nonneg (m t))]
    · have h₃ := not_not.mp (fun h => hx (subset_toMeasurable _ _ h) : x ∉ D) t
      change |∑ i, (f t (x i)-m t)| ≤ _
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact h₃
  let J := {w : E × (Fin n → X) | δ/κ*√n ≤ |∑ i, ψ w.1 (w.2 i)-n*∫ x, ψ w.1 x ∂P|}
  have hJ : MeasurableSet J := by
    have k₁ : Measurable fun e => ∫ x, ψ e x ∂P := hψ.stronglyMeasurable.integral_prod_right.measurable
    have k₂ : Measurable fun w : E × (Fin n → X) => ∑ i, ψ w.1 (w.2 i) := Finset.measurable_fun_sum _ fun i _ =>
      hψ.comp (by fun_prop : Measurable fun w : E × (Fin n → X) => (w.1,w.2 i))
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp (k₂.sub ((k₁.comp measurable_fst).const_mul _)))
  refine ⟨N ∪ J,hN.union hJ,fun e => ?_,fun e x hx t => ?_⟩
  · refine (measure_union_le {x | (e,x) ∈ N} {x | (e,x) ∈ J}).trans (add_le_add ?_ ?_)
    · have h := hN₁ e
      rwa [compl_compl,measure_toMeasurable] at h
    · refine (sum_tail_le (hψ₂ e) (hψ₁ e) n (show 0 < δ/κ*√n by positivity)).trans_eq
        (congrArg _ ?_)
      rw [mul_pow,hr₂]
      field_simp
  simp only [mem_union,not_or] at hx
  obtain ⟨k₁,k₂⟩ := hN₂ e x hx.1 (g t) (hg t)
  have k₃ : |∑ i, ψ e (x i)-n*∫ x, ψ e x ∂P| < δ/κ*√n := not_le.mp hx.2
  have k₆ : |m t| ≤ κ/2 := abs_le_of_sq_le_sq (by linarith [hv t,hv₀ t]) (by positivity)
  have e₁ (i : Fin n) : f t (x i) = g t (x i)+m t := (sub_add_cancel _ _).symm
  constructor
  · have k₇ : ∑ i, f t (x i)^2 ≤ ∑ i : Fin n, (2*g t (x i)^2+2*m t^2) :=
      Finset.sum_le_sum fun i _ => by rw [e₁]; nlinarith [sq_nonneg (g t (x i)-m t)]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at k₇
    rw [mul_pow,hr₂] at k₁
    have k₈ : 81*κ^2 ≤ δ^2 := by nlinarith
    have k₉ : m t^2 ≤ κ^2/4 := by linarith [hv t,hv₀ t]
    nlinarith [mul_le_mul_of_nonneg_right k₈ hn₀.le,mul_le_mul_of_nonneg_left k₉ hn₀.le,mul_nonneg hn₀.le (sq_nonneg κ)]
  · intro j₁ j₂
    change √n*(abs (m t)*_) ≤ _ at j₂
    have hi₂ : Integrable (fun x => ψ e x*f t x) P := (hi t).bdd_mul (hψ₂ e).aestronglyMeasurable (ae_of_all _ (hψ₁ e))
    have k₇ : ∫ x, ψ e x*g t x ∂P = (∫ x, ψ e x*f t x ∂P)-m t*∫ x, ψ e x ∂P := by
      have h : (fun x => ψ e x*g t x) = fun x => ψ e x*f t x-m t*ψ e x := funext fun x => by
        change ψ e x*(f t x-m t) = _
        ring
      rw [h,integral_sub hi₂ ((hψ₃ e).const_mul _),integral_const_mul]
    have k₈ : √n*|∫ x, ψ e x*g t x ∂P| ≤ 4*B*κ := by
      rw [k₇]
      have h := mul_le_mul_of_nonneg_left (abs_sub (∫ x, ψ e x*f t x ∂P) (m t*∫ x, ψ e x ∂P)) hr.le
      rw [abs_mul (m t)] at h
      linarith
    have k₉ := k₂ (by
      calc _ = √n*(√n*|∫ x, ψ e x*g t x ∂P|) := by rw [← mul_assoc,← sq,hr₂]
        _ ≤ √n*(4*B*κ) := mul_le_mul_of_nonneg_left k₈ hr.le
        _ = _ := by ring)
    have l₁ : ∑ i, ψ e (x i)*f t (x i) = ∑ i, ψ e (x i)*g t (x i)+m t*((∑ i, ψ e (x i)-n*∫ x, ψ e x ∂P)+n*∫ x, ψ e x ∂P) := by
      rw [sub_add_cancel,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e₁]
      ring
    have l₂ : |m t*(∑ i, ψ e (x i)-n*∫ x, ψ e x ∂P)| ≤ δ/2*√n := by
      rw [abs_mul]
      refine (mul_le_mul k₆ k₃.le (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    have l₃ : |m t*(n*∫ x, ψ e x ∂P)| ≤ δ/4*√n := by
      rw [abs_mul,abs_mul,abs_of_pos hn₀]
      calc _ = √n*(√n*(abs (m t)*abs (∫ x, ψ e x ∂P))) := by rw [← mul_assoc √(n:ℝ),← sq,hr₂]; ring
        _ ≤ √n*(δ/4) := mul_le_mul_of_nonneg_left (by nlinarith [mul_pos hB hκ]) hr.le
        _ = _ := by ring
    have l₄ : 33*B*(κ*√n) ≤ δ/4*√n := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hκB hr.le
    rw [l₁,mul_add]
    refine (abs_add_le _ _).trans ((add_le_add (k₉.trans l₄) ((abs_add_le _ _).trans (add_le_add l₂ l₃))).trans_eq ?_)
    ring

end NonparametricBayes.Thinning
