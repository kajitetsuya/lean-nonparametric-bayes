/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.IndividualTail
public import NonparametricBayes.Testing.IIDTests

/-! # Sieve tests without a joint likelihood ratio
GV (2017), Theorems 8.9 and 11.21, pp. 197–198 and 321–322.
Use a bounded test-weighted posterior observable. Its expectation
under each candidate law is automatically measurable in the parameter.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P : Measure X} {prior : Measure Θ} [IsFiniteMeasure prior]
    {K : Kernel Θ X} [IsMarkovKernel K] {R : Kernel X Θ} [IsMarkovKernel R]
    {A W S : Set Θ}

theorem IsPosterior.individual_tests_le (hR : IsPosterior prior K R)
    (ha : MeasurableSet A) (hw : MeasurableSet W) (hp : prior W ≠ 0)
    {z e u α β : ℝ≥0∞} (hz : z ≠ 0) (ht : z ≠ ∞)
    (hl : ∀ θ ∈ W, P {x | (K θ).rnDeriv P x < z} ≤ e)
    (hT : Testable P K (A ∩ S) α β)
    (hm : β * prior A + prior Sᶜ ≤ z * (u * prior W)) :
    (∫⁻ x, R x A ∂P) ≤ α + e + u := by
  obtain ⟨a,ha',hb,hsize,hmiss⟩ := hT
  let b := fun x => 1 - a x
  let f := fun x => R x A * b x
  have hbm : Measurable b := measurable_const.sub ha'
  have hf : Measurable f := (R.measurable_coe ha).mul hbm
  have hfb (x) : f x ≤ 1 := (mul_le_mul' prob_le_one (show b x ≤ 1 from tsub_le_self)).trans_eq (one_mul _)
  have h1 : (∫⁻ θ, ∫⁻ x, f x ∂K θ ∂prior) ≤ z * (u * prior W) := by
    rw [← Measure.lintegral_bind K.aemeasurable hf.aemeasurable]
    unfold f
    rw [hR.integrate_eq ha hbm]
    refine le_trans (b := ∫⁻ θ in A, β + Sᶜ.indicator 1 θ ∂prior) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem ha] with θ hθ
      by_cases hs : θ ∈ S
      · exact (hmiss θ ⟨hθ,hs⟩).trans le_self_add
      rw [indicator_of_mem (mem_compl hs),Pi.one_apply]
      exact (lintegral_mono (μ := K θ) (f := b) (g := fun _ => 1)
        (fun _ => tsub_le_self)).trans (by simp)
    rw [lintegral_add_left measurable_const,setLIntegral_const]
    exact (add_le_add le_rfl ((setLIntegral_le_lintegral A _).trans
      (lintegral_indicator_one_le _))).trans hm
  have h2 : (∫⁻ x, f x ∂P) ≤ e + u := by
    apply (ENNReal.mul_le_mul_iff_left hp (measure_ne_top _ _)).mp
    rw [add_mul,← setLIntegral_const]
    refine le_trans (b := ∫⁻ θ in W, e + z⁻¹ * (∫⁻ x, f x ∂K θ) ∂prior) ?_ ?_
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hw] with θ hθ
      exact (individual_tail_transfer_le (P := P) (Q := K θ) hf hfb hz ht).trans
        (add_le_add (hl θ hθ) le_rfl)
    rw [lintegral_add_left measurable_const,setLIntegral_const,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hz)]
    refine add_le_add le_rfl ((mul_le_mul' le_rfl
      ((setLIntegral_le_lintegral _ _).trans h1)).trans_eq ?_)
    rw [← mul_assoc,ENNReal.inv_mul_cancel hz ht,one_mul]
  rw [add_assoc]
  refine le_trans (b := ∫⁻ x, a x + f x ∂P) (lintegral_mono fun x => ?_) ?_
  · change R x A ≤ a x + R x A * b x
    rw [mul_comm]
    exact split_risk_le prob_le_one (add_tsub_cancel_of_le (hb x)).ge le_rfl
  rw [lintegral_add_left ha']
  exact add_le_add hsize h2

variable [IsProbabilityMeasure P]

theorem IsPosterior.individual_quadratic_le (hR : IsPosterior prior K R)
    (ha : MeasurableSet A) (hw : MeasurableSet W) {t : ℝ} (ht : 0 < t)
    (hm : ENNReal.ofReal (exp (-t)) ≤ prior W)
    (hk : ∀ θ ∈ W, ∃ hf : FiniteKL P (K θ), (kl P (K θ)).toReal ≤ t ∧
      centeredLogMoment P (K θ) 2 hf ≤ ENNReal.ofReal t)
    (hs : prior Sᶜ ≤ ENNReal.ofReal (exp (-(4*t)))) (hp : prior A ≤ 1)
    (hT : Testable P K (A ∩ S) (ENNReal.ofReal (exp (-t)))
      (ENNReal.ofReal (exp (-(4*t))))) :
    (∫⁻ x, R x A ∂P) ≤ ENNReal.ofReal (exp (-t)) + ENNReal.ofReal (1/t) +
      ENNReal.ofReal (2 * exp (-t)) := by
  refine hR.individual_tests_le ha hw ((ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le hm).ne'
    (ENNReal.ofReal_pos.mpr (exp_pos (-(t+t)))).ne' ENNReal.ofReal_ne_top ?_ hT ?_
  · intro θ hθ
    obtain ⟨hf,hk',hv⟩ := hk θ hθ
    refine (measure_setOf_lt_le_centeredLogMoment hf hk' ht (show (0:ℝ) < 2 by norm_num)).trans
      ((ENNReal.div_le_div_right hv _).trans_eq ?_)
    rw [rpow_two,← ENNReal.ofReal_div_of_pos (sq_pos_of_pos ht)]
    congr 1
    field_simp
  refine (add_le_add (mul_le_mul' le_rfl hp) hs).trans
    (le_trans ?_ (mul_le_mul' le_rfl (mul_le_mul' le_rfl hm)))
  rw [mul_one,← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (exp_pos _).le]
  have he : exp (-(4*t)) = exp (-(t+t))*exp (-t)*exp (-t) := by
    rw [← exp_add,← exp_add];congr 1;ring
  rw [he]
  exact ENNReal.ofReal_le_ofReal (by exact le_of_eq (by ring))

end NonparametricBayes
