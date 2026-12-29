/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.FullExponential
public import NonparametricBayes.Contraction.Contraction

/-! # Testing bounds under an above-one Rényi witness
Zhang and Gao, Convergence rates of variational posterior distributions,
arXiv:1712.02519, Theorem 2.1, PDF p. 6, conditions (C1)–(C3).
The experiment need not be a product experiment.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    {P : Measure X} [IsProbabilityMeasure P] {π : Measure Θ} [IsProbabilityMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]

theorem IsPosterior.renyi_risk_le (hR : IsPosterior π K R)
    {A S W : Set Θ} (hA : MeasurableSet A) (hW : MeasurableSet W)
    {u v t b δ c : ℝ} (hd : 0 < δ) (hp : ENNReal.ofReal (Real.exp (-u)) ≤ π W)
    (hm : ∀ θ ∈ W, P ≪ K θ ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (δ * llr P (K θ) x)) ∂P) ≤
        ENNReal.ofReal (Real.exp (δ*v)))
    (ht : b ≤ δ*(t-v)) (hb : b ≤ c) (hc : t+u+b ≤ c)
    (hs : π Sᶜ ≤ ENNReal.ofReal (Real.exp (-c)))
    (ha : Testable P K (A ∩ S) (ENNReal.ofReal (Real.exp (-c)))
      (ENNReal.ofReal (Real.exp (-c)))) :
    (∫⁻ x, R x A ∂P) ≤ 4 * ENNReal.ofReal (Real.exp (-b)) := by
  let a := ENNReal.ofReal (Real.exp (-b))
  let z := ENNReal.ofReal (Real.exp (-t)) * π W
  let e := ENNReal.ofReal (Real.exp (-c))
  have hp' := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hp).ne'
  have hz : z ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hp'
  have hzt : z ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hc' : e ≤ z * a := by
    refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl)
    unfold e a
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add,← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨f,hf,hle,hsize,hmiss⟩ := ha
  let g := fun x => 1 - f x
  have hg : Measurable g := measurable_const.sub hf
  have hsplit : ∀ x, 1 ≤ f x + g x := fun x => (add_tsub_cancel_of_le (hle x)).ge
  have hfail : P {x | (∫⁻ θ, ratio P K x θ ∂π) < z} ≤ a := by
    refine le_trans (measure_mono (t := {x | (∫⁻ θ, ratio P K x θ ∂π) ≤ z}) (fun x hx =>
        (show (∫⁻ θ, ratio P K x θ ∂π) < z from hx).le))
      ((evidence_full_exp_le (measurable_ratio P K) hW hp' (fun θ _ => ratio_ae P K θ) hd hm
        t).trans ?_)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  have hi : (∫⁻ θ in A, ∫⁻ x, g x ∂K θ ∂π) ≤ z * (a+a) := by
    calc
      _ ≤ ∫⁻ θ in A, e + Sᶜ.indicator 1 θ ∂π := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hA] with θ hθ
        by_cases h : θ ∈ S
        · exact (hmiss θ ⟨hθ, h⟩).trans le_self_add
        rw [indicator_of_mem (mem_compl h), Pi.one_apply]
        exact (lintegral_mono (μ := K θ) (f := g) (g := fun _ => 1)
          (fun _ => tsub_le_self)).trans (by simp)
      _ ≤ e + π Sᶜ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
        exact add_le_add ((mul_le_mul' le_rfl prob_le_one).trans (mul_one _).le)
          ((setLIntegral_le_lintegral A _).trans (lintegral_indicator_one_le _))
      _ ≤ _ := by rw [mul_add]; exact add_le_add hc' (hs.trans hc')
  have hj := mul_le_mul' (le_refl z⁻¹) hi
  rw [← mul_assoc, ENNReal.inv_mul_cancel hz hzt, one_mul] at hj
  have he : e ≤ a := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hb))
  apply (hR.risk_le hA (measurable_ratio _ _).lintegral_prod_right
    (withDensity_lintegral_ratio_le_bind _ _ _) hf hg hsplit hz hzt).trans
  apply (add_le_add (add_le_add (hsize.trans he) hfail) hj).trans
  change a + a + (a+a) ≤ 4 * a
  exact le_of_eq (by ring)

end NonparametricBayes
