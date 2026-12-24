/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.VariationDensity
public import NonparametricBayes.Dirichlet.ProcessUpdate
public import NonparametricBayes.Posterior.Sequential
public import Mathlib.Probability.Kernel.RadonNikodym

/-! # Transferring posterior assertions to observable laws
GV (2017), §1.3, pp. 6–7 and Theorem 7.16, p. 175.
The parameter map can be many-to-one. Measurability of
variation is verified under countable generation.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]

theorem IsPosterior.map_parameter {π : Measure Θ} [IsFiniteMeasure π]
    {K : Kernel Θ Y} [IsMarkovKernel K] {R : Kernel Y Θ} [IsMarkovKernel R]
    (h : IsPosterior π K R) {f : Θ → X} (hf : Measurable f)
    {L : Kernel X Y} [IsMarkovKernel L] (he : ∀ z, K z = L (f z)) :
    let _ := Kernel.IsMarkovKernel.map R hf
    IsPosterior (π.map f) L (R.map f) := by
  intro hF
  have hm : L ∘ₘ π.map f = K ∘ₘ π := by
    ext s hs
    rw [Measure.bind_apply hs L.aemeasurable,Measure.bind_apply hs K.aemeasurable,
      lintegral_map (L.measurable_coe hs) hf]
    exact lintegral_congr fun z => congrArg (fun m : Measure Y => m s) (he z).symm
  unfold IsPosterior
  rw [hm]
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht,Measure.map_apply measurable_swap (hs.prod ht),
    preimage_swap_prod,Measure.compProd_apply_prod ht hs,
    setLIntegral_map ht (L.measurable_coe hs) hf]
  simp_rw [Kernel.map_apply' _ hf _ ht]
  have hu := congrArg (fun μ : Measure (Y × Θ) => μ (s ×ˢ (f ⁻¹' t))) (show
    (K ∘ₘ π) ⊗ₘ R = (π ⊗ₘ K).map Prod.swap from h)
  simp only [Measure.compProd_apply_prod hs (hf ht),Measure.map_apply measurable_swap
    (hs.prod (hf ht)),preimage_swap_prod,Measure.compProd_apply_prod (hf ht) hs] at hu
  exact hu.trans (lintegral_congr fun z => congrArg (fun m : Measure Y => m s) (he z))

theorem measurable_tv_kernel [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    (P Q : Kernel Θ X) [IsFiniteKernel P] [IsFiniteKernel Q] :
    Measurable (fun z => tvDist (P z) (Q z)) := by
  let M := P + Q
  let d := fun z x => |(P.rnDeriv M z x).toReal - (Q.rnDeriv M z x).toReal|
  have hd : Measurable (Function.uncurry d) := continuous_abs.measurable.comp
    ((P.measurable_rnDeriv M).ennreal_toReal.sub (Q.measurable_rnDeriv M).ennreal_toReal)
  have he : (fun z => tvDist (P z) (Q z)) =
      fun z => (∫⁻ x, ENNReal.ofReal (d z x) ∂M z).toReal := by
    funext z
    have hp : P z ≪ M z := Measure.AbsolutelyContinuous.rfl.add_right _
    have hq : Q z ≪ M z := Measure.AbsolutelyContinuous.rfl.add_right' _
    rw [tvDist_density hp hq]
    have hi : Integrable (fun x => |((P z).rnDeriv (M z) x).toReal -
        ((Q z).rnDeriv (M z) x).toReal|) (M z) :=
      (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hi.aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    refine lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := P) (η := M) (a := z),
      Kernel.rnDeriv_eq_rnDeriv_measure (κ := Q) (η := M) (a := z)] with x hx hy
    simp only [d,hx,hy]
  rw [he]
  exact (Measurable.lintegral_kernel_prod_right (κ := M)
    (f := fun z x => ENNReal.ofReal (d z x)) hd.ennreal_ofReal).ennreal_toReal

theorem measurable_tv_law [MeasurableSpace.CountableOrCountablyGenerated (ProbabilityMeasure X) X]
    (P : Measure X) [IsFiniteMeasure P] :
    Measurable (fun q : ProbabilityMeasure X => tvDist P (q : Measure X)) :=
  measurable_tv_kernel (Kernel.const (ProbabilityMeasure X) P) (sampleOnce X)

end NonparametricBayes
