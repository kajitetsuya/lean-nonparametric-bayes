/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module

public import NonparametricBayes.SpeciesSampling.PoissonTilt

/-!
# Poisson processes with a tilted intensity, as a kernel

The law of a Poisson process with the intensity exp(-g(p,x))ν(dx) is a measurable function of the parameter p, for every measurable g. The proof uses the tilting formula and the finite parts of the process.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.PoissonKernels
open FinitePoisson PoissonTilt
variable {X P : Type*} [MeasurableSpace X] [MeasurableSpace P] {ν : Measure X} [SFinite ν] {g : P × X → ℝ≥0∞}

theorem measurable_exponent (ν : Measure X) [SFinite ν] (hg : Measurable g) : Measurable fun p => exponent ν fun x => g (p,x) := by
  have h : Measurable fun q : P × X => 1-expNeg (g q) := measurable_const.sub (measurable_expNeg.comp hg)
  exact h.lintegral_prod_right'

/-- The integral with respect to a sum of measures, as a function that is measurable in the parameter and in the parts. -/
def partsIntegral (g : P × X → ℝ≥0∞) (q : P × (ℕ → Measure X)) : ℝ≥0∞ := ∑' n, ∫⁻ x, g (q.1,x) ∂selfKernel (q.2 n)

theorem measurable_partsIntegral (hg : Measurable g) : Measurable (partsIntegral g) := by
  refine Measurable.tsum fun n => ?_
  have hm : Measurable fun q : P × (ℕ → Measure X) => q.2 n := (measurable_pi_apply n).comp measurable_snd
  let κ : Kernel (P × (ℕ → Measure X)) X := selfKernel.comap (fun q : P × (ℕ → Measure X) => q.2 n) hm
  have h : Measurable fun r : (P × (ℕ → Measure X)) × X => g (r.1.1,r.2) := hg.comp (measurable_fst.fst.prodMk measurable_snd)
  exact h.lintegral_kernel_prod_right' (κ := κ)

omit [MeasurableSpace P] in
theorem partsIntegral_eq (g : P × X → ℝ≥0∞) (p : P) {ω : ℕ → Measure X} (h : ∀ n, ω n univ < ⊤) : partsIntegral g (p,ω) = ∫⁻ x, g (p,x) ∂Measure.sum ω := by
  rw [lintegral_sum_measure]
  exact tsum_congr fun n => by rw [selfKernel_apply (h n)]

/-- An integral with respect to a Poisson process is a measurable function of the parameter, also if the integrand depends on the integral of g. -/
theorem measurable_mean {G : P × ℝ≥0∞ × Measure X → ℝ≥0∞} (hg : Measurable g) (hG : Measurable G) : Measurable fun p => ∫⁻ N, G (p,∫⁻ x, g (p,x) ∂N,N) ∂PoissonProcess.law ν := by
  have h₁ (p : P) : ∫⁻ N, G (p,∫⁻ x, g (p,x) ∂N,N) ∂PoissonProcess.law ν = ∫⁻ ω, G (p,partsIntegral g (p,ω),Measure.sum ω) ∂PoissonProcess.parts ν := by
    have m₁ : Measurable fun N : Measure X => G (p,∫⁻ x, g (p,x) ∂N,N) := hG.comp (measurable_const.prodMk ((Measure.measurable_lintegral (hg.comp measurable_prodMk_left)).prodMk measurable_id))
    rw [PoissonProcess.law,lintegral_map m₁ PoissonProcess.measurable_sum]
    refine lintegral_congr_ae
        ((ae_all_iff.mpr fun n => PoissonProcess.ae_part_lt ν n).mono fun ω hω => ?_)
    beta_reduce
    rw [partsIntegral_eq g p hω]
  simp_rw [h₁]
  have m₂ : Measurable fun q : P × (ℕ → Measure X) => G (q.1,partsIntegral g q,Measure.sum q.2) := hG.comp (measurable_fst.prodMk ((measurable_partsIntegral hg).prodMk (PoissonProcess.measurable_sum.comp measurable_snd)))
  exact m₂.lintegral_prod_right'

open Classical in
/-- The law of the Poisson process with the intensity exp(-g(p,x))ν(dx), as a function of p. If the tilting exponent is infinite, the value is the law without tilting. -/
def tiltKernel (ν : Measure X) [SFinite ν] (hg : Measurable g) : Kernel P (Measure X) where
  toFun p := if exponent ν (fun x => g (p,x)) = ⊤ then PoissonProcess.law ν else PoissonProcess.law (tilted ν fun x => g (p,x))
  measurable' := by
    have hs : MeasurableSet {p | exponent ν (fun x => g (p,x)) = ⊤} := measurable_exponent ν hg (measurableSet_singleton ⊤)
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    let D (p : P) : ℝ≥0∞ := (expNeg (exponent ν fun x => g (p,x)))⁻¹*∫⁻ N, expNeg (∫⁻ x, g (p,x) ∂N)*A.indicator 1 N ∂PoissonProcess.law ν
    have hD : Measurable D := by
      have hG : Measurable fun q : P × ℝ≥0∞ × Measure X => expNeg q.2.1*A.indicator (1 : Measure X → ℝ≥0∞) q.2.2 := (measurable_expNeg.comp measurable_snd.fst).mul ((measurable_one.indicator hA).comp measurable_snd.snd)
      exact (measurable_expNeg.comp (measurable_exponent ν hg)).inv.mul (measurable_mean hg hG)
    have h₁ : (fun p => (if exponent ν (fun x => g (p,x)) = ⊤ then PoissonProcess.law ν else PoissonProcess.law (tilted ν fun x => g (p,x))) A) = {p | exponent ν (fun x => g (p,x)) = ⊤}.piecewise (fun _ => PoissonProcess.law ν A) D := by
      funext p
      by_cases h : exponent ν (fun x => g (p,x)) = ⊤
      · rw [ite_eq_left h,piecewise_eq_of_mem {p | exponent ν (fun x => g (p,x)) = ⊤} _ _ h]
      · rw [ite_eq_right h,piecewise_eq_of_notMem {p | exponent ν (fun x => g (p,x)) = ⊤} _ _ h]
        change _ = (expNeg (exponent ν fun x => g (p,x)))⁻¹*∫⁻ N, expNeg (∫⁻ x, g (p,x) ∂N)*A.indicator 1 N ∂PoissonProcess.law ν
        have hp : Measurable fun x => g (p,x) := hg.comp measurable_prodMk_left
        rw [lintegral_law_eq_expNeg hp (measurable_one.indicator hA),← mul_assoc,
            ENNReal.inv_mul_cancel (expNeg_ne_zero h)
              (expNeg_ne_top _),one_mul,lintegral_indicator_one hA]
    rw [h₁]
    exact measurable_const.piecewise hs hD

theorem tiltKernel_eq_law (hg : Measurable g) {p : P} (h : exponent ν (fun x => g (p,x)) ≠ ⊤) :
    tiltKernel ν hg p = PoissonProcess.law (tilted ν fun x => g (p,x)) := by
  classical
  exact ite_eq_right h

instance (hg : Measurable g) : IsMarkovKernel (tiltKernel ν hg) := ⟨fun p => by
  classical
  change IsProbabilityMeasure (if exponent ν (fun x => g (p,x)) = ⊤ then PoissonProcess.law ν else PoissonProcess.law (tilted ν fun x => g (p,x)))
  split_ifs <;> infer_instance⟩

/-- The tilting formula for a family of tilts. It needs no condition on the exponent. -/
theorem lintegral_tiltKernel (hg : Measurable g) (p : P) {H : Measure X → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ N, expNeg (∫⁻ x, g (p,x) ∂N)*H N ∂PoissonProcess.law ν = expNeg (exponent ν fun x => g (p,x))*∫⁻ N, H N ∂tiltKernel ν hg p := by
  have hp : Measurable fun x => g (p,x) := hg.comp measurable_prodMk_left
  rw [lintegral_law_eq_expNeg hp hH]
  by_cases h : exponent ν (fun x => g (p,x)) = ⊤
  · simp only [h,expNeg_top,zero_mul]
  · rw [tiltKernel_eq_law hg h]

end NonparametricBayes.PoissonKernels
