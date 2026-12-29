/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Kernel.Posterior

@[expose] public section

/-!
# Posterior versions and changes of sampling law

GV (2017), §1.3, pp. 5–8. Separate existence of a regular conditional distribution
from statements about arbitrary supplied versions. The uniqueness argument uses
countable generation or a countable domain, without a standard Borel existence premise.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
  {π : Measure Θ} {K : Kernel Θ X} {Q R : Kernel X Θ} {P : Measure X}

/-- A selected reverse disintegration, allowing subprobabilities. GV §1.3, p. 6.
S-finiteness rules out the default zero composition-product on unsupported inputs. -/
def IsPosterior (π : Measure Θ) (K : Kernel Θ X) (Q : Kernel X Θ)
    [SFinite π] [IsSFiniteKernel K] [IsSFiniteKernel Q] : Prop :=
  (K ∘ₘ π) ⊗ₘ Q = (π ⊗ₘ K).map Prod.swap

/-- Any eventwise posterior statement under the predictive law transfers to a dominated
sampling law. This step requires no kernel existence assumption (GV p. 6). -/
theorem transfer_ae {m : Measure X} (h : P ≪ m) {A : X → Prop}
    (ha : ∀ᵐ x ∂m, A x) : ∀ᵐ x ∂P, A x := h.ae_le ha

section Finite
variable [IsFiniteMeasure π] [IsFiniteKernel K] [IsFiniteKernel Q] [IsFiniteKernel R]

/-- Uniqueness relative to any dominated truth. GV §1.3, pp. 6–7. -/
theorem IsPosterior.ae_eq [MeasurableSpace.CountableOrCountablyGenerated X Θ]
    (hQ : IsPosterior π K Q) (hR : IsPosterior π K R) (hP : P ≪ K ∘ₘ π) :
    Q =ᵐ[P] R :=
  hP.ae_le (Kernel.ae_eq_of_compProd_eq (Eq.trans hQ (Eq.symm hR)))

/-- A common s-finite dominator of the likelihoods implies posterior domination by
the prior. Forward direction of GV Lemma 1.2 (p. 8), for any given version. -/
theorem IsPosterior.ae_absolutelyContinuous_prior
    [MeasurableSpace.CountableOrCountablyGenerated X Θ]
    (hQ : IsPosterior π K Q)
    {ν : Measure X} [SFinite ν] (h : ∀ᵐ θ ∂π, K θ ≪ ν) :
    ∀ᵐ x ∂(K ∘ₘ π), Q x ≪ π := by
  suffices (K ∘ₘ π) ⊗ₘ Q ≪ ν.prod π by
    rw [← Measure.compProd_const] at this
    exact this.kernel_of_compProd
  rw [show (K ∘ₘ π) ⊗ₘ Q = _ from hQ, ← Measure.prod_swap]
  suffices π ⊗ₘ K ≪ π.prod ν from this.map measurable_swap
  rw [← Measure.compProd_const]
  exact Measure.AbsolutelyContinuous.compProd_right h

/-- Reverse direction of GV Lemma 1.2 (p. 8). A common dominator of the posteriors
forces the predictive law itself to dominate almost every experiment law. -/
theorem IsPosterior.ae_absolutelyContinuous_bind [MeasurableSpace.CountableOrCountablyGenerated Θ X]
    (hQ : IsPosterior π K Q)
    {ν : Measure Θ} [SFinite ν] (h : ∀ᵐ x ∂(K ∘ₘ π), Q x ≪ ν) :
    ∀ᵐ θ ∂π, K θ ≪ K ∘ₘ π := by
  suffices π ⊗ₘ K ≪ ν.prod (K ∘ₘ π) by
    rw [← Measure.compProd_const] at this
    exact this.kernel_of_compProd
  have hh : (K ∘ₘ π) ⊗ₘ Q ≪ (K ∘ₘ π).prod ν := by
    rw [← Measure.compProd_const]
    exact Measure.AbsolutelyContinuous.compProd_right h
  have hs := hh.map measurable_swap
  unfold IsPosterior at hQ
  rw [hQ, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq,
    Measure.map_id, Measure.prod_swap] at hs
  exact hs

/-- Simultaneous canonical dominators for a supplied joint disintegration. -/
theorem IsPosterior.ac_iff [MeasurableSpace.CountableOrCountablyGenerated X Θ]
    [MeasurableSpace.CountableOrCountablyGenerated Θ X] (hQ : IsPosterior π K Q) :
    (∀ᵐ x ∂(K ∘ₘ π), Q x ≪ π) ↔ ∀ᵐ θ ∂π, K θ ≪ K ∘ₘ π :=
  ⟨hQ.ae_absolutelyContinuous_bind, hQ.ae_absolutelyContinuous_prior⟩

/-- A standard Borel prior space suffices for existence (GV §1.3, p. 6). -/
theorem isPosterior_canonical [StandardBorelSpace Θ] [Nonempty Θ] :
    IsPosterior π K (posterior K π) :=
  compProd_posterior_eq_map_swap

end Finite
end NonparametricBayes
