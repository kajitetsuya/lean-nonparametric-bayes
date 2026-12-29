/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TiltedRow
public import NonparametricBayes.Fractional.DensityPowerUpdate
public import NonparametricBayes.Mixture.SigmaProduct

/-! # Cancellation of a common denominator
GV (2017), (8.46)–(8.47) and Theorem 8.36, p. 220. The
denominator need only be positive under the true sampling law.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P μ : Measure X} {π : Measure Θ} [IsFiniteMeasure π]
    {p : Θ → X → ℝ} {r : X → ℝ} {n : ℕ}

noncomputable def relativeWeight (p : Θ → X → ℝ) (r : X → ℝ) :=
  fun θ x => p θ x / r x

theorem relativeWeight_measurable (hp : Measurable (Function.uncurry p)) (hr : Measurable r) :
    Measurable (Function.uncurry (relativeWeight p r)) :=
  hp.div (hr.comp measurable_snd)

omit [MeasurableSpace X] [MeasurableSpace Θ] in
theorem repeatedWeight_div {x : Fin n → X} (h : ∀ i, 0 < r (x i)) :
    repeatedWeight (relativeWeight p r) n x =
      fun θ => ENNReal.ofReal ((∏ i, r (x i))⁻¹) * repeatedWeight p n x θ := by
  funext θ
  have ht := Finset.prod_pos (s := Finset.univ) fun i _ => h i
  unfold repeatedWeight repeatedDensity relativeWeight
  rw [Finset.prod_div_distrib, div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.mpr ht).le]

theorem relative_update_ae [IsProbabilityMeasure P] (hp : Measurable (Function.uncurry p))
    (hr : Measurable r) (hx : ∀ᵐ x ∂P, 0 < r x) (F : Kernel (Fin n → X) Θ)
    [IsMarkovKernel F] :
    updateKernel π (repeatedWeight (relativeWeight p r) n)
      (repeatedWeight_measurable (relativeWeight_measurable hp hr) n) F =ᵐ[sampleLaw P n]
    updateKernel π (repeatedWeight p n) (repeatedWeight_measurable hp n) F := by
  have h : ∀ᵐ x ∂sampleLaw P n, ∀ i, 0 < r (x i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hx
  filter_upwards [h] with x hx'
  change weightedUpdate π (repeatedWeight (relativeWeight p r) n x) (F x) = weightedUpdate π _ (F x)
  rw [repeatedWeight_div hx']
  exact weightedUpdate_scale _ _ _ ⟨ENNReal.ofReal_pos.mpr
    (inv_pos.mpr (Finset.prod_pos fun i _ => hx' i)), ENNReal.ofReal_lt_top⟩

theorem ae_lintegral_repeatedWeight_lt_top [IsProbabilityMeasure P] [SigmaFinite μ]
    (hP : P ≪ μ) (hp : Measurable (Function.uncurry p)) (hn : ∀ θ x, 0 ≤ p θ x)
    (hb : ∀ᵐ θ ∂π, (∫⁻ x, ENNReal.ofReal (p θ x) ∂μ) ≤ 1)
    (hx : ∀ᵐ x ∂P, 0 < r x) (n : ℕ) :
    ∀ᵐ x ∂sampleLaw P n, (∫⁻ θ, repeatedWeight (relativeWeight p r) n x θ ∂π) < ∞ := by
  have hfin : ∀ᵐ x ∂sampleLaw μ n, (∫⁻ θ, repeatedWeight p n x θ ∂π) < ∞ := by
    apply ae_lt_top (repeatedWeight_measurable hp n).lintegral_prod_right
    rw [lintegral_lintegral_swap (repeatedWeight_measurable hp n).aemeasurable]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => 1) ?_) (by simp [measure_lt_top]))
    filter_upwards [hb] with θ hθ
    have hm : Measurable (p θ) := hp.comp measurable_prodMk_left
    have he (x : Fin n → X) : repeatedWeight p n x θ = ∏ i, ENNReal.ofReal (p θ (x i)) :=
      ENNReal.ofReal_prod_of_nonneg fun _ _ => hn _ _
    simp_rw [he]
    rw [lintegral_sigma_pi (P := fun _ : Fin n => μ)
      (f := fun _ x => ENNReal.ofReal (p θ x)) (fun _ => hm.ennreal_ofReal)]
    simpa using pow_le_pow_left hθ n
  have h : ∀ᵐ x ∂sampleLaw P n, ∀ i, 0 < r (x i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hx
  filter_upwards [h,(absolutelyContinuous_pi_sigma (fun _ : Fin n => hP)).ae_le hfin] with x hx' hf
  rw [repeatedWeight_div hx',lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

end NonparametricBayes
