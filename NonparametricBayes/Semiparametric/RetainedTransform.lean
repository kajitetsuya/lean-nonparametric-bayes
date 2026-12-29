/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LocalizedWeak

/-! # Lifting a restricted Laplace limit to the complete posterior
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF p. 8. All objects may vary with the row and the observation, and convergence may be along the outer-probability filter.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology BoundedContinuousFunction

variable {I : Type*} {l : Filter I} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {S : ∀ i, Set (X i)} {f h : ∀ i, X i → ℝ} {Q : ProbabilityMeasure ℝ}

theorem tendsto_transfer_weak (hf : ∀ i, Measurable (f i)) (hh : ∀ i, Measurable (h i))
    (hm : ∀ i, MeasurableSet (S i)) (he : ∀ i, EqOn (f i) (h i) (S i))
    (hs : Tendsto (fun i => P i (S i)ᶜ) l (𝓝 0))
    (ht : Tendsto (fun i => law (P i) (hh i)) l (𝓝 Q)) :
    Tendsto (fun i => law (P i) (hf i)) l (𝓝 Q) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g
  have hu := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs).const_mul (2*‖g‖)
  rw [ENNReal.toReal_zero,mul_zero] at hu
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd := hu.add (tendsto_iff_dist_tendsto_zero.mp hg)
  rw [add_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ => dist_nonneg) (fun i => ?_)
  exact (dist_triangle _ (∫ y, g y ∂(law (P i) (hh i) : Measure ℝ)) _).trans
    (add_le_add (transfer_error_le (hf i) (hh i) (hm i) (he i) g) le_rfl)

theorem tendsto_retained_gaussian {v : ℝ≥0}
    (hf : ∀ i, Measurable (f i)) (hm : ∀ i, MeasurableSet (S i))
    (hs : Tendsto (fun i => P i (S i)ᶜ) l (𝓝 0))
    (ht : ∀ t : ℝ, Tendsto (fun i => ∫⁻ x in S i, expo t (f i x) ∂P i)
      l (𝓝 (ENNReal.ofReal (exp ((v:ℝ)*t^2/2))))) :
    Tendsto (fun i => law (P i) (hf i)) l (𝓝 (centered v)) := by
  refine tendsto_transfer_weak hf (fun i => (hf i).indicator (hm i)) hm
    (fun i x hx => (indicator_of_mem hx _).symm) hs (tendsto_weak_gaussian fun t => ?_)
  have he := (ht t).add hs
  rw [add_zero] at he
  exact he.congr (fun i => (truncated_transform_eq (P := P i) (hf i) (hm i) t).symm)

end NonparametricBayes.FractionalPosterior
