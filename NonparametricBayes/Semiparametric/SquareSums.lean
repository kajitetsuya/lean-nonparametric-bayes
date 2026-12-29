/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SubsetSums

/-! # Sums of squares of a small empirical process
This result replaces the contraction inequality for squares in the proof of Theorem 1 of Ray and van der Vaart, Annals of Statistics 48 (2020), pp. 14–16 of the PDF. If the centered sums of a class are uniformly small with high probability and the variances are small, the sums of squares are uniformly small with high probability. The exceptional set is measurable, and the class need not be countable.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace NonparametricBayes.SignCube

variable {Z T : Type*} [MeasurableSpace Z] {F : Measure Z} [IsProbabilityMeasure F] {n : ℕ} {g : T → Z → ℝ} {K : ℝ}

/-- A function of the finitely many events that hold is measurable. -/
theorem measurable_pattern {X : Type*} [MeasurableSpace X] {J : Type*} [Finite J] {s : J → Set X} (hs : ∀ j, MeasurableSet (s j)) (φ : Set J → ℝ) :
    Measurable fun x => φ {j | x ∈ s j} := by
  let _ : MeasurableSpace (Set J) := ⊤
  have h : Measurable fun x => {j | x ∈ s j} := by
    refine measurable_to_countable' fun A => ?_
    have h₁ : (fun x => {j | x ∈ s j}) ⁻¹' {A} = ⋂ j, {x | x ∈ s j ↔ j ∈ A} := by
      ext x
      simp only [mem_preimage,mem_singleton_iff,Set.ext_iff,mem_ofPred_eq,mem_iInter]
    rw [h₁]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hj : j ∈ A
    · simp only [hj,iff_true]
      exact hs j
    · simp only [hj,iff_false]
      exact (hs j).compl
  exact (measurable_from_top (f := φ)).comp h

/-- The coordinates with a given sign. -/
def signPart (e : Fin n → Bool) (b : Bool) : Finset (Fin n) := Finset.univ.filter fun i => e i = b

theorem signed_eq (e : Fin n → Bool) (v : Fin n → ℝ) : signed e v =
    (∑ i ∈ signPart e true, v i)-∑ i ∈ signPart e false, v i := by
  simp only [signed,signPart,Finset.sum_filter,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases e i <;> simp [sgn]

/-- The sums of squares are uniformly small outside a measurable set. -/
theorem exists_square_sums (hg : ∀ t, MemLp (g t) 2 F) (h₀ : ∀ t, ∫ z, g t z ∂F = 0) (hK : 0 < K)
    (hv : ∀ t, n*∫ z, g t z^2 ∂F ≤ K^2/4)
    {G : Set (Fin n → Z)} (hG : MeasurableSet G) (hs : ∀ x ∈ G, ∀ t, |∑ i, g t (x i)| ≤ K) :
    ∃ N : Set (Fin n → Z), MeasurableSet N ∧ (Measure.pi fun _ => F) N ≤ 48*(Measure.pi fun _ => F) Gᶜ ∧
      ∀ x ∉ N, ∀ t, ∑ i, g t (x i)^2 ≤ 32*K^2 := by
  let μ := Measure.pi fun _ : Fin n => F
  choose B hB hB₁ hB₂ using exists_sums hg h₀ hK hv hG hs
  let s : (Fin n → Bool) → Set (Fin n → Z) := fun e => (B (signPart e true) ∪ B (signPart e false))ᶜ
  have hs₁ (e : Fin n → Bool) : MeasurableSet (s e) := ((hB _).union (hB _)).compl
  let c : Set (Fin n → Bool) → ℝ := fun A => mean fun e => if e ∈ A then 0 else 1
  have hm : Measurable fun x => c {e | x ∈ s e} := measurable_pattern hs₁ c
  have hc (A : Set (Fin n → Bool)) (h : c A ≤ 1/12) (v : Fin n → ℝ) (hv : v ∈ smallSums A (4*K)) : ∑ i, v i^2 ≤ 32*K^2 :=
    (square_le h hv).trans_eq (by ring)
  refine ⟨{x | 1/12 < c {e | x ∈ s e}},measurableSet_lt measurable_const hm,?_,fun x hx t => ?_⟩
  · have h₁ : ∫⁻ x, ENNReal.ofReal (c {e | x ∈ s e}) ∂μ ≤ 4*μ Gᶜ := by
      have h₂ (x : Fin n → Z) : ENNReal.ofReal (c {e | x ∈ s e}) = ENNReal.ofReal (2^n)⁻¹*∑ e, (s e)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) x := by
        simp only [c,mean]
        rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg fun e _ => by split_ifs <;> norm_num]
        refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
        by_cases h : x ∈ s e <;> simp [h]
      simp only [h₂]
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun e _ => measurable_const.indicator (hs₁ e).compl),
        lintegral_finsetSum _ fun e _ => measurable_const.indicator (hs₁ e).compl]
      have h₃ (e : Fin n → Bool) : ∫⁻ x, (s e)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) x ∂μ ≤ 4*μ Gᶜ := by
        rw [lintegral_indicator_const (hs₁ e).compl,one_mul,compl_compl]
        refine (measure_union_le _ _).trans ((add_le_add (hB₁ _) (hB₁ _)).trans_eq ?_)
        rw [← add_mul]
        norm_num
        rfl
      refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun e _ => h₃ e) _).trans_eq ?_
      rw [Finset.card_univ,Fintype.card_pi,Finset.prod_const,Fintype.card_bool,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
        ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow two_pos.le,ENNReal.ofReal_ofNat,Nat.cast_pow,Nat.cast_ofNat,
        ENNReal.inv_mul_cancel (by simp) (by simp),one_mul]
    have h₄ := mul_meas_ge_le_lintegral₀ (μ := μ) hm.ennreal_ofReal.aemeasurable (ENNReal.ofReal (1/12))
    have h₅ : μ {x | 1/12 < c {e | x ∈ s e}} ≤ μ {x | ENNReal.ofReal (1/12) ≤ ENNReal.ofReal (c {e | x ∈ s e})} :=
      measure_mono fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt hx)
    have h₆ : (12:ℝ≥0∞)*ENNReal.ofReal (1/12) = 1 := by
      rw [show (12:ℝ≥0∞) = ENNReal.ofReal 12 by simp,← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    calc _ ≤ 12*(ENNReal.ofReal (1/12)*μ {x | ENNReal.ofReal (1/12) ≤ ENNReal.ofReal (c {e | x ∈ s e})}) := by
          rw [← mul_assoc,h₆,one_mul]
          exact h₅
      _ ≤ 12*(4*μ Gᶜ) := mul_le_mul_right (h₄.trans h₁) _
      _ = _ := by rw [← mul_assoc]; norm_num; rfl
  · have h : c {e | x ∈ s e} ≤ 1/12 := not_lt.mp hx
    have h₁ : (fun i => g t (x i)) ∈ smallSums {e | x ∈ s e} (4*K) := by
      intro e he
      have h₂ : x ∉ B (signPart e true) ∧ x ∉ B (signPart e false) := by
        rw [← not_or]
        exact he
      rw [signed_eq]
      refine (abs_sub _ _).trans ((add_le_add (hB₂ _ x h₂.1 t) (hB₂ _ x h₂.2 t)).trans_eq (by ring))
    exact hc _ h _ h₁

end NonparametricBayes.SignCube
