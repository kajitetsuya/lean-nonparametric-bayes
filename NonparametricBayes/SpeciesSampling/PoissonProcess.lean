/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.FinitePoisson
public import NonparametricBayes.Fractional.SwapProducts
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Poisson random measures with an s-finite intensity
GV (2017), Appendix J, Lemma J.2 and Proposition J.3, pp. 593–595. The random measure is an independent sum over finite parts of the intensity. Its transform and the Mecke formula hold for every s-finite intensity on every measurable space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.PoissonProcess
open FinitePoisson

variable {X : Type*} [MeasurableSpace X]

theorem continuous_expNeg : Continuous expNeg := (ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal).inv

theorem measurable_sum : Measurable (Measure.sum : (ℕ → Measure X) → Measure X) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [Measure.sum_apply _ hA]
  exact Measurable.tsum fun n => (Measure.measurable_coe hA).comp (measurable_pi_apply n)

/-- The independent finite parts. -/
def parts (ν : Measure X) [SFinite ν] : Measure (ℕ → Measure X) := Measure.infinitePi fun n => FinitePoisson.law (sfiniteSeq ν n)

instance (ν : Measure X) [SFinite ν] : IsProbabilityMeasure (parts ν) := by unfold parts; infer_instance

/-- The law of a Poisson random measure with an s-finite intensity. -/
def law (ν : Measure X) [SFinite ν] : Measure (Measure X) := (parts ν).map Measure.sum

instance (ν : Measure X) [SFinite ν] : IsProbabilityMeasure (law ν) := (Measure.isProbabilityMeasure_map_iff measurable_sum.aemeasurable).mpr inferInstance

theorem tendsto_expNeg_tsum (f : ℕ → ℝ≥0∞) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, expNeg (f i)) atTop (𝓝 (expNeg (∑' i, f i))) := by
  have h := (continuous_expNeg.tendsto _).comp (ENNReal.tendsto_nat_tsum f)
  refine h.congr fun n => ?_
  exact expNeg_sum _ _

theorem lintegral_law_eq_expNeg (ν : Measure X) [SFinite ν] {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ N, expNeg (∫⁻ x, f x ∂N) ∂law ν = expNeg (∫⁻ x, 1-expNeg (f x) ∂ν) := by
  let a (N : Measure X) := expNeg (∫⁻ x, f x ∂N)
  have ha : Measurable a := measurable_expNeg.comp (Measure.measurable_lintegral hf)
  have h₁ : ∫⁻ N, a N ∂law ν = ∫⁻ ω, expNeg (∑' n, ∫⁻ x, f x ∂ω n) ∂parts ν := by
    rw [law,lintegral_map ha measurable_sum]
    exact lintegral_congr fun ω => by simp only [a,lintegral_sum_measure]
  have h₂ (n : ℕ) : ∫⁻ ω, ∏ i ∈ Finset.range n, a (ω i) ∂parts ν = ∏ i ∈ Finset.range n, expNeg (∫⁻ x, 1-expNeg (f x) ∂sfiniteSeq ν i) := by
    have hi : iIndepFun (fun i (ω : ℕ → Measure X) => a (ω i)) (parts ν) :=
      iIndepFun_infinitePi (P := fun n => FinitePoisson.law (sfiniteSeq ν n)) (X := fun _ => a) fun _ => ha
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi fun i => ha.comp (measurable_pi_apply i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact ((measurePreserving_eval_infinitePi (fun n => FinitePoisson.law (sfiniteSeq ν n))
        i).lintegral_comp ha).trans (FinitePoisson.lintegral_law_eq_expNeg _ hf)
  have h₃ : Tendsto (fun n => ∫⁻ ω, ∏ i ∈ Finset.range n, a (ω i) ∂parts ν) atTop (𝓝 (∫⁻ ω, expNeg (∑' n, ∫⁻ x, f x ∂ω n) ∂parts ν)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
        (fun n => ae_of_all _ fun ω => ?_) (by simp) (ae_of_all _ fun ω => tendsto_expNeg_tsum _)
    · exact Finset.measurable_fun_prod _ fun i _ => ha.comp (measurable_pi_apply i)
    · exact Finset.prod_le_one fun i _ => expNeg_le_one _
  have h₄ := tendsto_expNeg_tsum fun n => ∫⁻ x, 1-expNeg (f x) ∂sfiniteSeq ν n
  rw [← lintegral_sum_measure,sum_sfiniteSeq] at h₄
  simp_rw [h₂] at h₃
  change ∫⁻ N, a N ∂law ν = _
  rw [h₁]
  exact tendsto_nhds_unique h₃ h₄

theorem sum_update (ω : ℕ → Measure X) (n : ℕ) (μ N : Measure X) : Measure.sum (Function.update ω n (μ+N)) = μ+Measure.sum (Function.update ω n N) := by
  ext A hA
  rw [add_apply,Measure.sum_apply _ hA,Measure.sum_apply _ hA,tsum_eq_add_tsum_ite n,tsum_eq_add_tsum_ite (f := fun i => Function.update ω n N i A) n]
  simp only [Function.update_self,add_apply,add_assoc]
  congr 2
  refine tsum_congr fun i => ?_
  by_cases hi : i = n
  · simp [hi]
  · simp [hi]

theorem measurePreserving_update_fst (ν : Measure X) [SFinite ν] (n : ℕ) :
    MeasurePreserving (fun z : (ℕ → Measure X) × Measure X => Function.update z.1 n z.2)
      ((parts ν).prod (FinitePoisson.law (sfiniteSeq ν n))) (parts ν) :=
  measurePreserving_fst.comp
      (TemperedPosterior.measurePreserving_exchange (fun n => FinitePoisson.law (sfiniteSeq ν n)) n)

theorem measurable_self {F : X × Measure X → ℝ≥0∞} (hF : Measurable F) : Measurable fun N : Measure X => ∫⁻ x, F (x,N) ∂selfKernel N :=
  Measurable.lintegral_kernel_prod_right' (f := fun p : Measure X × X => F (p.2,p.1)) (hF.comp measurable_swap)

theorem ae_part_lt (ν : Measure X) [SFinite ν] (n : ℕ) : ∀ᵐ ω ∂parts ν, ω n univ < ⊤ :=
  (measurePreserving_eval_infinitePi (fun n => FinitePoisson.law (sfiniteSeq ν n))
      n).quasiMeasurePreserving.ae (ae_ae_finite_lt (sfiniteSeq ν n))

/-- The Mecke formula for an s-finite intensity. -/
theorem lintegral_parts_eq_lintegral_law (ν : Measure X) [SFinite ν] {F : X × Measure X → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ x, F (x,Measure.sum ω) ∂Measure.sum ω ∂parts ν = ∫⁻ N, ∫⁻ x, F (x,Measure.dirac x+N) ∂ν ∂law ν := by
  have h₀ : Measurable fun p : X × Measure X => F (p.1,Measure.dirac p.1+p.2) := hF.comp (measurable_fst.prodMk ((Measure.measurable_dirac.comp measurable_fst).add measurable_snd))

  have hk (n : ℕ) : Measurable fun ω : ℕ → Measure X => ∫⁻ x, F (x,Measure.sum ω) ∂selfKernel (ω n) :=
    Measurable.lintegral_kernel_prod_right' (κ := selfKernel.comap (fun ω : ℕ → Measure X => ω n) (measurable_pi_apply n)) (f := fun p : (ℕ → Measure X) × X => F (p.2,Measure.sum p.1)) (hF.comp (measurable_snd.prodMk (measurable_sum.comp measurable_fst)))
  have h₁ : ∫⁻ ω, ∫⁻ x, F (x,Measure.sum ω) ∂Measure.sum ω ∂parts ν = ∑' n, ∫⁻ ω, ∫⁻ x, F (x,Measure.sum ω) ∂selfKernel (ω n) ∂parts ν := by
    rw [← lintegral_tsum fun n => (hk n).aemeasurable]
    refine lintegral_congr_ae ((ae_all_iff.mpr (ae_part_lt ν)).mono fun ω hω => ?_)
    beta_reduce
    rw [lintegral_sum_measure]
    exact tsum_congr fun n => by rw [selfKernel_apply (hω n)]
  have h₂ : Measurable fun N : Measure X => ∫⁻ x, F (x,Measure.dirac x+N) ∂ν := Measurable.lintegral_prod_left' h₀
  have h₂' (n : ℕ) : Measurable fun N : Measure X => ∫⁻ x, F (x,Measure.dirac x+N) ∂sfiniteSeq ν n := Measurable.lintegral_prod_left' h₀
  rw [h₁,law,lintegral_map h₂ measurable_sum]
  have h₃ (ω : ℕ → Measure X) : ∫⁻ x, F (x,Measure.dirac x+Measure.sum ω) ∂ν = ∑' n, ∫⁻ x, F (x,Measure.dirac x+Measure.sum ω) ∂sfiniteSeq ν n := by
    rw [← lintegral_sum_measure,sum_sfiniteSeq]
  simp_rw [h₃]
  have h₅ (n : ℕ) : Measurable fun ω : ℕ → Measure X => ∫⁻ x, F (x,Measure.dirac x+Measure.sum ω) ∂sfiniteSeq ν n := (h₂' n).comp measurable_sum
  rw [lintegral_tsum fun n => (h₅ n).aemeasurable]
  refine tsum_congr fun n => ?_
  have hr := measurePreserving_update_fst ν n
  have hu : Measurable fun z : (ℕ → Measure X) × Measure X => Function.update z.1 n z.2 := hr.measurable
  rw [← hr.lintegral_comp (hk n),← hr.lintegral_comp (h₅ n)]
  refine (lintegral_prod _ ((hk n).comp hu).aemeasurable).trans (Eq.trans ?_ (lintegral_prod _ ((h₅ n).comp hu).aemeasurable).symm)
  refine lintegral_congr fun ω => ?_
  simp only [Function.update_self,Function.comp_apply]
  have hv : Measurable fun N : Measure X => Measure.sum (Function.update ω n N) := measurable_sum.comp (hu.comp measurable_prodMk_left)
  have h₄ :=
      FinitePoisson.mecke_eq (sfiniteSeq ν n)
        (F := fun p => F (p.1,Measure.sum (Function.update ω n p.2)))
          (hF.comp (measurable_fst.prodMk (hv.comp measurable_snd)))
  simp only [sum_update] at h₄
  rw [← h₄]
  exact lintegral_congr_ae
      ((ae_ae_finite_lt (sfiniteSeq ν n)).mono fun N hN => by beta_reduce; rw [selfKernel_apply hN])

end NonparametricBayes.PoissonProcess
