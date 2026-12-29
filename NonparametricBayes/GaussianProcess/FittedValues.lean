/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RegressionLimit
public import NonparametricBayes.PolyaTree.ParameterPosterior

/-! # Posterior transport through fitted values
GV (2017), Theorem 11.23, p. 323. The prior on a process may
live on a different measurable space, with an observed signal
map that changes with the sample size. Equality of observation
laws is required only almost everywhere under the joint prior.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal
namespace NonparametricBayes

theorem IsPosterior.change_experiment {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {prior : Measure Θ} [IsFiniteMeasure prior]
    {K L : Kernel Θ X} [IsMarkovKernel K] [IsMarkovKernel L]
    {R : Kernel X Θ} [IsMarkovKernel R] (hR : IsPosterior prior K R)
    (h : K =ᵐ[prior] L) : IsPosterior prior L R := by
  have he : K ∘ₘ prior = L ∘ₘ prior := Measure.bind_congr_right h
  unfold IsPosterior
  rw [← he,← Measure.compProd_congr h]
  exact hR

theorem IsPosterior.map_signal {Θ E U X : Type*} [MeasurableSpace Θ] [MeasurableSpace E]
    [MeasurableSpace U] [MeasurableSpace X]
    {prior : Measure Θ} [IsProbabilityMeasure prior] {ν : Measure U} [IsProbabilityMeasure ν]
    {K : Kernel (Θ × U) X} [IsMarkovKernel K] {L : Kernel (E × U) X} [IsMarkovKernel L]
    {R : Kernel X (Θ × U)} [IsMarkovKernel R] (hR : IsPosterior (prior.prod ν) K R)
    {f : Θ → E} (hf : Measurable f)
    (h : ∀ᵐ z ∂prior.prod ν, K z = L (f z.1,z.2)) :
    let _ := Kernel.IsMarkovKernel.map R (hf.prodMap (show Measurable (id : U → U) from measurable_id))
    IsPosterior ((prior.map f).prod ν) L (R.map (Prod.map f id)) := by
  intro hQ
  have hg : Measurable (Prod.map f (id : U → U)) := hf.prodMap measurable_id
  let J := L.comap (Prod.map f id) hg
  have he : K =ᵐ[prior.prod ν] J := h
  have hh := (hR.change_experiment he).map_parameter hg (L := L) (fun _ => rfl)
  have hi : (prior.prod ν).map (Prod.map f (id : U → U)) = (prior.map f).prod ν := by
    rw [← Measure.map_prod_map _ _ hf measurable_id,Measure.map_id]
  simpa only [hi] using hh

theorem Rejects.preimage {I : Type*} {l : Filter I} {X Θ E : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (E i)]
    {P : ∀ i, Measure (X i)} {R : ∀ i, Kernel (X i) (Θ i)}
    {A : ∀ i, Set (E i)} {f : ∀ i, Θ i → E i}
    (h : Rejects l P (fun i => (R i).map (f i)) A)
    (hf : ∀ i, Measurable (f i)) (ha : ∀ i, MeasurableSet (A i)) :
    Rejects l P R (fun i => f i ⁻¹' A i) := by
  intro d hd ht
  refine (h d hd ht).congr fun i => ?_
  simp_rw [Kernel.map_apply' _ (hf i) _ (ha i)]

variable {E : Type*} [MeasurableSpace E] {n : ℕ} {q : E → Fin n → ℝ}

def regressionDraw (q : E → Fin n → ℝ) (x : E × ℝ) (y : Fin n → ℝ) (i : Fin n) :=
  x.2*y i+q x.1 i

theorem regressionDraw_measurable (hq : Measurable q) :
    Measurable (Function.uncurry (regressionDraw q)) := by
  unfold Function.uncurry regressionDraw
  fun_prop

def fittedExperiment (hq : Measurable q) : Kernel (E × ℝ) (Fin n → ℝ) where
  toFun x := (singleNoise n).map (regressionDraw q x)
  measurable' := by
    have : IsProbabilityMeasure (singleNoise n) := isProbabilityMeasure_singleNoise n
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hm (x) : Measurable (regressionDraw q x) :=
      (regressionDraw_measurable hq).comp measurable_prodMk_left
    simp_rw [Measure.map_apply (hm _) hA]
    exact measurable_measure_prodMk_left ((regressionDraw_measurable hq) hA)

theorem fittedExperiment_eq_fixedRegressionLaw (hq : Measurable q) (x : E × ℝ) :
    fittedExperiment hq x = fixedRegressionLaw (q x.1) x.2 := by
  let g := fun (i : Fin n) (y : ℝ) => x.2*y + q x.1 i
  have he (i) : (gaussianReal 0 1).map (g i) = gaussianReal (q x.1 i) (fixedNoiseVariance x.2) := by
    rw [show g i = (· + q x.1 i) ∘ (x.2 * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    simp only [mul_zero,zero_add,mul_one]
    rfl
  change (singleNoise n).map (fun y : Fin n → ℝ => fun i => g i (y i)) = _
  unfold singleNoise fixedRegressionLaw normalProduct
  rw [Measure.pi_map_pi (f := g) (fun i => (show Measurable (g i) by unfold g;fun_prop).aemeasurable)]
  simp_rw [he]

theorem isMarkovKernel_fittedExperiment (hq : Measurable q) :
    IsMarkovKernel (fittedExperiment hq) := by
  constructor
  intro x
  rw [fittedExperiment_eq_fixedRegressionLaw]
  exact isProbabilityMeasure_fixedRegressionLaw _ _

end NonparametricBayes
