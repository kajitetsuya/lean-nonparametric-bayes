/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.ProjectiveEntropy
public import NonparametricBayes.Series.SequenceRisk

/-! # Transferring posterior versions for Gaussian sequence experiments
GV (2017), §1.3, pp. 6–7 and Theorem 9.21, p. 257.
A finite set of prior variances can be arbitrary. The shift outside
it needs finite squared norm in noise units.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes
open Hellinger
variable {ι : Type*}

theorem absolutelyContinuous_infinitePi_of_kl_sum {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (h : (∑' i, kl (P i) (Q i)) ≠ ∞) : Measure.infinitePi P ≪ Measure.infinitePi Q := by
  refine absolutelyContinuous_projective h fun I => ?_
  rw [Measure.infinitePi_map_restrict,Measure.infinitePi_map_restrict]
  change kl (Measure.pi _) (Measure.pi _) ≤ _
  rw [kl_eq_sum,Finset.univ_eq_attach,Finset.sum_attach I (fun i => kl (P i) (Q i))]
  exact sum_le_tsum I

theorem absolutelyContinuous_sequenceLaw (I : Finset ι) (m t : ι → ℝ) (w v : ι → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i ∉ I, w i = 0)
    (he : (∑' i, ENNReal.ofReal ((t i-m i)^2/(2*(v i:ℝ)))) ≠ ∞) :
    sequenceLaw t v ≪ sequenceExperiment v ∘ₘ sequenceLaw m w := by
  classical
  let ν := fun i => gaussianReal (m i) (w i+v i)
  let Q := fun i => gaussianReal (t i) (v i)
  have hj := compProd_infinitePi_eq_map_swap (π := fun i => gaussianReal (m i) (w i))
    (K := fun i => gaussianObservation (v i))
    (R := fun i => gaussianPosterior (m i) (w i) (v i))
    (ν := ν) (fun i => compProd_gaussianReal_add_eq_map_swap _ _ (hv i))
  have heq : sequenceExperiment v ∘ₘ sequenceLaw m w = Measure.infinitePi ν := by
    have hh : (sequenceExperiment v ∘ₘ sequenceLaw m w) ⊗ₘ sequencePosterior m w v =
        Measure.infinitePi ν ⊗ₘ sequencePosterior m w v :=
      Eq.trans (sequencePosterior_isPosterior m w v hv) hj.symm
    ext s hs
    have ht := congrArg (fun μ : Measure ((ι → ℝ) × (ι → ℝ)) => μ (s ×ˢ univ)) hh
    simpa only [Measure.compProd_apply_prod hs MeasurableSet.univ,measure_univ,
      setLIntegral_const,one_mul] using ht
  rw [heq]
  refine absolutelyContinuous_infinitePi_of_kl_sum Q ν ?_
  let a := fun i => if i ∈ I then kl (Q i) (ν i) else 0
  have hf : ∀ i, FiniteKL (Q i) (ν i) :=
    fun i => (exists_toReal_kl_eq_normalKL _ _ (hv i)
      (by have := hv i;positivity : w i+v i ≠ 0)).choose
  have ha : (∑' i, a i) ≠ ∞ := by
    rw [tsum_eq_sum (s := I) (fun i hi => by simp [a,hi])]
    refine ENNReal.sum_ne_top.mpr fun i hi => ?_
    simpa only [a,ite_eq_left hi] using (hf i).ne
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ha,he⟩)
  rw [← tsum_add]
  refine tsum_le_tsum fun i => ?_
  by_cases hi : i ∈ I
  · simp [a,hi]
  have hV : (v i:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hv i)
  obtain ⟨hk,ht,_⟩ := exists_toReal_kl_eq_normalKL (t i) (m i) (hv i) (hv i)
  simp only [a,ite_eq_right hi,zero_add,Q,ν,hw i hi]
  rw [← ENNReal.ofReal_toReal hk.ne,ht,normalKL,div_self hV,Real.log_one]
  simp

theorem sequencePosterior_ae [Countable ι] (I : Finset ι) (m t : ι → ℝ) (w v : ι → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i ∉ I, w i = 0)
    (he : (∑' i, ENNReal.ofReal ((t i-m i)^2/(2*(v i:ℝ)))) ≠ ∞)
    {R : Kernel (ι → ℝ) (ι → ℝ)} [IsMarkovKernel R]
    (hR : IsPosterior (sequenceLaw m w) (sequenceExperiment v) R) :
    R =ᵐ[sequenceLaw t v] sequencePosterior m w v :=
  hR.ae_eq (sequencePosterior_isPosterior m w v hv)
    (absolutelyContinuous_sequenceLaw I m t w v hv hw he)

end NonparametricBayes
