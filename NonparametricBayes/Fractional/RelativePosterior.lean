/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.RelativeWeight

/-! # Identifying all versions of a misspecified posterior
GV (2017), §1.3, pp. 6–7 and Theorem 8.36, p. 220. The
witness transfers predictive uniqueness to the true law, including
for candidates which do not dominate the comparator.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {P μ : Measure X} {π : Measure Θ} [IsFiniteMeasure π]
    {p : Θ → X → ℝ} {r : X → ℝ} {n : ℕ}

theorem absolutelyContinuous_withDensity_ofReal_of_positive_density (hP : P ≪ μ) {f : X → ℝ}
    (hm : Measurable f)
    (hp : ∀ᵐ x ∂P, 0 < f x) : P ≪ μ.withDensity (fun x => ENNReal.ofReal (f x)) := by
  apply Measure.ae_le_iff_absolutelyContinuous.mp
  intro s hs
  have he := (ae_withDensity_iff (p := fun x => x ∈ s) hm.ennreal_ofReal).mp hs
  filter_upwards [hP.ae_le he,hp] with x hx hu using hx (ENNReal.ofReal_pos.mpr hu).ne'

variable [IsProbabilityMeasure P] [SigmaFinite μ] {Q : Θ → Measure X}
    [∀ θ, IsProbabilityMeasure (Q θ)]
    {K : Kernel Θ (Fin n → X)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X) Θ} [IsMarkovKernel R]

theorem sampleLaw_density_eq (hp : Measurable (Function.uncurry p)) (hn : ∀ θ x, 0 ≤ p θ x)
    {θ : Θ} (hd : Q θ = μ.withDensity (fun x => ENNReal.ofReal (p θ x))) (n : ℕ) :
    sampleLaw (Q θ) n = (sampleLaw μ n).withDensity (fun x => repeatedWeight p n x θ) := by
  have he (x : Fin n → X) : repeatedWeight p n x θ = ∏ i, ENNReal.ofReal (p θ (x i)) :=
    ENNReal.ofReal_prod_of_nonneg fun _ _ => hn _ _
  have hm : Measurable (p θ) := hp.comp measurable_prodMk_left
  simp_rw [he]
  exact (pi_withDensity_sigma_eq (P := fun _ : Fin n => Q θ) (Q := fun _ => μ)
    (f := fun _ x => ENNReal.ofReal (p θ x)) (fun _ => hm.ennreal_ofReal)
    (fun _ => hd.symm)).symm

theorem IsPosterior.relative_ae [MeasurableSpace.CountableOrCountablyGenerated (Fin n → X) Θ]
    (hR : IsPosterior π K R) (hP : P ≪ μ)
    (hp : Measurable (Function.uncurry p)) (hn : ∀ θ x, 0 ≤ p θ x)
    (hd : ∀ᵐ θ ∂π, Q θ = μ.withDensity (fun x => ENNReal.ofReal (p θ x)))
    (hk : ∀ᵐ θ ∂π, K θ = sampleLaw (Q θ) n)
    (hr : Measurable r) (hx : ∀ᵐ x ∂P, 0 < r x)
    {W : Set Θ} (hw : π W ≠ 0) {u : ℝ}
    (hc : ∀ θ ∈ W, LogComparator P (relativeWeight p r θ) u) :
    R =ᵐ[sampleLaw P n] updateKernel π (repeatedWeight (relativeWeight p r) n)
      (repeatedWeight_measurable (relativeWeight_measurable hp hr) n) R := by
  refine EventuallyEq.trans ?_ (relative_update_ae hp hr hx R).symm
  apply hR.ae_eq (isPosterior_updateKernel (ν := sampleLaw μ n)
    (repeatedWeight_measurable hp n) ?_ R)
  · apply absolutelyContinuous_bind_of_mass
    intro hz
    apply hw
    refine measure_mono_null_ae ?_ hz
    filter_upwards [hd,hk] with θ hθ hkθ
    intro hθw
    change sampleLaw P n ≪ K θ
    rw [hkθ]
    have ha : P ≪ Q θ := by
      rw [hθ]
      apply absolutelyContinuous_withDensity_ofReal_of_positive_density hP
          (hp.comp measurable_prodMk_left)
      obtain ⟨f,_,_,_,he⟩ := hc θ hθw
      filter_upwards [he,hx] with x he' hx'
      have ht : 0 < p θ x / r x := lt_of_lt_of_eq (Real.exp_pos _) he'.symm
      exact (div_pos_iff_of_pos_right hx').mp ht
    exact absolutelyContinuous_pi (fun _ : Fin n => ha)
  · filter_upwards [hd,hk] with θ hθ hkθ using hkθ.trans (sampleLaw_density_eq hp hn hθ n)

end NonparametricBayes
