/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.PredictionEnergy

/-! # A single approximant transfers empirical to population loss
Rosa, arXiv:2512.20503v1, Theorem 3, PDF p. 13. Approximation can be pointwise uniform
or simultaneous on the data and almost everywhere under the
population. The latter form avoids an implicit change of versions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix

variable {ι X : Type*} [Fintype ι] {n : ℕ} {x : Fin n → X} {f : X → ι → ℝ}
    {g h : X → ℝ} {R r s a b e : ℝ}

def UniformApprox (f : X → ι → ℝ) (g : X → ℝ) (a : ℝ) :=
  ∃ v : ι → ℝ, ∀ x, |g x-f x ⬝ᵥ v| ≤ a

theorem UniformApprox.sub (hg : UniformApprox f g a) (hh : UniformApprox f h b) :
    UniformApprox f (fun x => g x-h x) (a+b) := by
  obtain ⟨u,hu⟩ := hg
  obtain ⟨v,hv⟩ := hh
  refine ⟨u-v,fun y => ?_⟩
  rw [dotProduct_sub,show g y-h y-(f y ⬝ᵥ u-f y ⬝ᵥ v) =
    (g y-f y ⬝ᵥ u)-(h y-f y ⬝ᵥ v) by ring]
  exact (abs_sub _ _).trans (add_le_add (hu y) (hv y))

variable [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

theorem transfer_le (hn : 0 < n) (hf : Measurable f) (hb : ∀ᵐ y ∂P, f y ⬝ᵥ f y ≤ R)
    (hs : Stable f (population P f) r s x)
    (hg : Integrable (fun y => g y ^ 2) P)
    (he : empiricalLoss x g ≤ n*e^2)
    (v : ι → ℝ) (ha : ∀ i, |g (x i)-f (x i) ⬝ᵥ v| ≤ a)
    (hp : ∀ᵐ y ∂P, |g y-f y ⬝ᵥ v| ≤ b) :
    (∫ y, g y ^ 2 ∂P) ≤ 8*e^2+8*a^2+2*b^2 := by
  have ht : form (population P f) v ≤ 4*(e^2+a^2) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
    linarith [(hs v).2.2,energy_le ha]
  linarith [population_proxy_le hf hb hg hp]

theorem uniform_transfer_le (hn : 0 < n) (hf : Measurable f) (hb : ∀ᵐ y ∂P, f y ⬝ᵥ f y ≤ R)
    (hs : Stable f (population P f) r s x)
    (hg : Integrable (fun y => (g y-h y)^2) P)
    (he : empiricalLoss x (fun y => g y-h y) ≤ n*e^2)
    (ha : UniformApprox f g a) (hp : UniformApprox f h b) :
    (∫ y, (g y-h y)^2 ∂P) ≤ 8*e^2+10*(a+b)^2 := by
  obtain ⟨v,hv⟩ := ha.sub hp
  exact (transfer_le (g := fun y => g y-h y) hn hf hb hs hg he v (fun i => hv (x i))
    (ae_of_all _ hv)).trans_eq (by ring)

end NonparametricBayes.EmpiricalGram
