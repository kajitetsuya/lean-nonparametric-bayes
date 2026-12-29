/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.IID
public import Mathlib.Probability.Independence.InfinitePi

/-! # Amplifying weak tests on independent blocks
GV (2017), Theorem 6.16, pp. 138–140. The block size can depend on the
alternative. The same block test is reused across all alternatives in the set.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace X]

/-- Any disjoint placement of k blocks of m observations in n i.i.d. draws
recovers exactly the product law on the space of blocks. -/
theorem measurePreserving_sampleLaw (P : Measure X) [IsProbabilityMeasure P] {k m n : ℕ}
    (g : (Fin k × Fin m) ↪ Fin n) :
    MeasurePreserving (fun x : Fin n → X => fun i j => x (g (i,j)))
      (sampleLaw P n) (sampleLaw (sampleLaw P m) k) := by
  have hi : iIndepFun (fun i : Fin n => fun ω : Fin n → X => ω i) (sampleLaw P n) :=
    iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  have hf : MeasurePreserving (fun x : Fin n → X => fun ij => x (g ij))
      (sampleLaw P n) (Measure.pi fun _ : Fin k × Fin m => P) := by
    refine ⟨by fun_prop, ?_⟩
    rw [(hi.precomp g.injective).map_fun_eq_pi_map
      (fun i => (measurable_pi_apply (g i)).aemeasurable)]
    congr 1
    funext i
    exact (measurePreserving_eval (fun _ : Fin n => P) (g i)).map_eq
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin k) (Fin m) X)
      (Measure.pi fun _ : Fin k × Fin m => P) (sampleLaw (sampleLaw P m) k) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi, sampleLaw] using
      Measure.infinitePi_map_curry (fun (_ : Fin k) (_ : Fin m) => P)
  exact hc.comp hf

private theorem score_small {P : Measure X} [IsProbabilityMeasure P]
    {f : X → ℝ≥0∞} (hf : Measurable f)
    (h : (∫⁻ x, f x ∂P) ≤ ENNReal.ofReal (1/8)) :
    (∫⁻ x, (2:ℝ≥0∞)⁻¹ + 2 * f x ∂P) ≤ ENNReal.ofReal (3/4) := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hf]
  apply (add_le_add le_rfl (mul_le_mul' le_rfl h)).trans
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private theorem score_pair (a b : ℝ≥0∞) (h : 1 ≤ a+b) :
    1 ≤ (2⁻¹ + 2*a) * (2⁻¹ + 2*b) := by
  rw [add_mul, mul_add, mul_add]
  apply h.trans
  have h₂ : (2:ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [← mul_assoc, h₂, one_mul, mul_comm (2*a) (2⁻¹), ← mul_assoc, h₂, one_mul]
  rw [add_comm a b]
  exact add_le_add le_add_self le_self_add

/-- Amplify both error probabilities simultaneously. Neither the parameter
space nor the null law needs to be dominated by an ambient reference. -/
theorem testable_amplify_test {P : Measure X} [IsProbabilityMeasure P]
    (q : Θ → Measure X) [∀ θ, IsProbabilityMeasure (q θ)]
    {A : Set Θ} {m k n : ℕ} (hkm : k*m ≤ n)
    (ht : Testable (sampleLaw P m) (fun θ => sampleLaw (q θ) m) A
      (ENNReal.ofReal (1/8)) (ENNReal.ofReal (1/8))) :
    Testable (sampleLaw P n) (fun θ => sampleLaw (q θ) n) A
      (ENNReal.ofReal (3/4) ^ k) (ENNReal.ofReal (3/4) ^ k) := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k × Fin m) (β := Fin n)
    (by simpa using hkm)
  let Y := fun x : Fin n → X => fun i j => x (g (i,j))
  obtain ⟨φ, hφ, hle, hsize, hmiss⟩ := ht
  let ψ := fun x => 1 - φ x
  have hψ : Measurable ψ := measurable_const.sub hφ
  let prodScore := fun (f : (Fin m → X) → ℝ≥0∞) (x : Fin n → X) =>
    ∏ i : Fin k, ((2:ℝ≥0∞)⁻¹ + 2 * f (Y x i))
  have hprod (f : (Fin m → X) → ℝ≥0∞) (hf : Measurable f) :
      Measurable (prodScore f) := by
    unfold prodScore Y
    fun_prop
  have bound (Q : Measure X) [IsProbabilityMeasure Q] (f : (Fin m → X) → ℝ≥0∞)
      (hf : Measurable f) (h : (∫⁻ x, f x ∂sampleLaw Q m) ≤ ENNReal.ofReal (1/8)) :
      (∫⁻ x, prodScore f x ∂sampleLaw Q n) ≤ ENNReal.ofReal (3/4) ^ k := by
    let u := fun x => (2:ℝ≥0∞)⁻¹ + 2 * f x
    have hu : Measurable u := measurable_const.add (measurable_const.mul hf)
    have hp : Measurable (fun x : Fin k → Fin m → X => ∏ i, u (x i)) :=
      Finset.measurable_prod _ fun i _ => hu.comp (measurable_pi_apply _)
    apply ((measurePreserving_sampleLaw Q g).lintegral_comp hp).le.trans
    unfold sampleLaw
    rw [lintegral_pi_prod (f := fun _ => u) (fun _ => hu), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left (score_small hf h) _
  let B := {x | 1 ≤ prodScore φ x}
  have hB : MeasurableSet B := measurableSet_le measurable_const (hprod φ hφ)
  refine ⟨B.indicator 1, measurable_const.indicator hB, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ B <;> simp [h]
  · apply le_trans _ (bound P φ hφ hsize)
    refine lintegral_mono fun x => ?_
    by_cases h : x ∈ B
    · rw [indicator_of_mem h, Pi.one_apply]
      exact h
    simp [h]
  intro θ hθ
  apply le_trans _ (bound (q θ) ψ hψ (hmiss θ hθ))
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ B
  · simp [hx]
  rw [indicator_of_notMem hx, tsub_zero]
  have hs : 1 ≤ prodScore φ x * prodScore ψ x := by
    unfold prodScore
    rw [← Finset.prod_mul_distrib]
    exact Finset.one_le_prod (fun i _ => score_pair _ _ (add_tsub_cancel_of_le (hle _)).ge)
  exact hs.trans ((mul_le_mul' (le_of_not_ge hx) le_rfl).trans (one_mul _).le)

end NonparametricBayes
