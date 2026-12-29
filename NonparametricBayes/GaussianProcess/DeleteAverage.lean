/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.LeaveOneOut

/-! # The exact iid averaging identity for a deleted observation
Rosa, arXiv:2512.20503v1, Theorem 1. Measurability is needed for the conditional risk,
not for a data-dependent factorization of the Gram matrix.
The identity is valid even for infinite expected losses.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

open EmpiricalGram
attribute [local instance] isProbabilityMeasure_sample

variable {X F : Type*} [MeasurableSpace X] [MeasurableSpace F] {n : ℕ}
    {P : Measure X} [IsProbabilityMeasure P]

def split (i : Fin (n+1)) (x : Fin (n+1) → X) : X × (Fin n → X) :=
  (x i, x ∘ i.succAbove)

theorem measurePreserving_split (P : Measure X) [IsProbabilityMeasure P] (i : Fin (n+1)) :
    MeasurePreserving (split i) (sample P (n+1)) (P.prod (sample P n)) :=
  measurePreserving_piFinSuccAbove (fun _ => P) i

theorem lintegral_sample_eq {L : X × (Fin n → X) → ℝ≥0∞} (hl : Measurable L) :
    (∫⁻ x, ∑ i : Fin (n+1), L (split i x) ∂sample P (n+1)) =
      (n+1:ℝ≥0∞)*(∫⁻ u, ∫⁻ z, L (z,u) ∂P ∂sample P n) := by
  rw [lintegral_finsetSum (f := fun i x => L (split i x)) _
      (fun i _ => hl.comp (measurePreserving_split P i).measurable)]
  have he (i : Fin (n+1)) : (∫⁻ x, L (split i x) ∂sample P (n+1)) =
      ∫⁻ u, ∫⁻ z, L (z,u) ∂P ∂sample P n := by
    rw [(measurePreserving_split P i).lintegral_comp hl,lintegral_prod_symm' _ hl]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one]

variable {Q : Kernel (Fin n → X) F} [IsMarkovKernel Q]
    {loss : X → F → ℝ≥0∞} {A : Set F} {t : ℝ≥0∞}

def testLoss (Q : Kernel (Fin n → X) F) (loss : X → F → ℝ≥0∞) (z : X × (Fin n → X)) :=
  ∫⁻ f, loss z.1 f ∂Q z.2

theorem measurable_testLoss (hl : Measurable (Function.uncurry loss)) :
    Measurable (testLoss Q loss) := by
  let K : Kernel (X × (Fin n → X)) F := Q.comap Prod.snd (show Measurable
    (Prod.snd : X × (Fin n → X) → Fin n → X) from measurable_snd)
  have hm : Measurable (fun p : (X × (Fin n → X)) × F => loss p.1.1 p.2) :=
    hl.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact hm.lintegral_kernel_prod_right' (κ := K)

theorem add_le_lintegral_sample (hl : Measurable (Function.uncurry loss)) (ha : MeasurableSet A)
    (he : ∀ f ∈ A, t ≤ ∫⁻ z, loss z f ∂P) :
    (n+1:ℝ≥0∞)*(t*(∫⁻ u, Q u A ∂sample P n)) ≤
      ∫⁻ x, ∑ i : Fin (n+1), testLoss Q loss (split i x) ∂sample P (n+1) := by
  rw [lintegral_sample_eq (measurable_testLoss hl),← lintegral_const_mul _ (Q.measurable_coe ha)]
  refine mul_le_mul' le_rfl (lintegral_mono fun u => ?_)
  rw [← setLIntegral_const]
  change _ ≤ ∫⁻ z, ∫⁻ f, loss z f ∂Q u ∂P
  rw [lintegral_lintegral_swap hl.aemeasurable]
  exact (setLIntegral_mono' ha he).trans (setLIntegral_le_lintegral _ _)

end NonparametricBayes.RidgeRegression
