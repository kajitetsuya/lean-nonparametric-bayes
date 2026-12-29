/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.BallAtoms

/-! # Support of a weighted Gaussian coordinate sum
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equation (3.1), p. 7. A closed constraint true almost surely continues to hold when finitely many independent coordinates are set to prescribed values.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise
open scoped Topology

variable {w : ℕ → ℝ≥0} {A : Set ℝ≥0∞}

theorem energy_update (w : ℕ → ℝ≥0) (i : ℕ) (z : Seq) (x : ℝ) :
    energy w (Function.update z i x) =
      ENNReal.ofReal ((w i:ℝ)*x^2) +
        ∑' j, if j = i then 0 else ENNReal.ofReal ((w j:ℝ)*z j^2) := by
  rw [energy,tsum_eq_add_tsum_ite i,Function.update_self]
  congr 1
  refine tsum_congr fun j => ?_
  by_cases h : j = i <;> simp [h]

theorem continuous_energy (w : ℕ → ℝ≥0) (i : ℕ) (z : Seq) :
    Continuous (fun x => energy w (Function.update z i x)) := by
  simp_rw [energy_update]
  exact (ENNReal.continuous_ofReal.comp (by fun_prop)).add continuous_const

theorem ae_freeze_mem {f : Seq → ℝ≥0∞}
    (i : ℕ) (hc : ∀ z : Seq, Continuous (fun x => f (Function.update z i x)))
    (hA : IsClosed A) (h : ∀ᵐ z ∂standard ℕ, f z ∈ A) (u : ℝ) :
    ∀ᵐ z ∂standard ℕ, f (Function.update z i u) ∈ A := by
  have hh := Measure.ae_ae_of_ae_prod ((measurePreserving_update_fst i).quasiMeasurePreserving.ae h)
  filter_upwards [hh] with z hz
  have he : ∀ᵐ x ∂(volume : Measure ℝ), f (Function.update z i x) ∈ A :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le hz
  by_contra hn
  have ho := (hA.preimage (hc z)).isOpen_compl
  exact ho.measure_ne_zero volume ⟨u,hn⟩ (measure_eq_zero_iff_ae_notMem.mpr
    (he.mono fun _ hx => notMem_compl_iff.mpr hx))

def impose (u : Seq) (N : ℕ) (z : Seq) (j : ℕ) := if j < N then u j else z j

theorem ae_impose_mem (hA : IsClosed A) (h : ∀ᵐ z ∂standard ℕ, energy w z ∈ A) (u : Seq)
    (N : ℕ) : ∀ᵐ z ∂standard ℕ, energy w (impose u N z) ∈ A := by
  induction N with
  | zero =>
    have he (z : Seq) : impose u 0 z = z := by funext i;simp [impose]
    simpa only [he] using h
  | succ N ih =>
    have he (z : Seq) (x : ℝ) :
        impose u N (Function.update z N x) = Function.update (impose u N z) N x := by
      funext j
      by_cases hj : j = N <;> simp [impose,hj]
    have hc (z : Seq) : Continuous (fun x => energy w (impose u N (Function.update z N x))) := by
      simp_rw [he]
      exact continuous_energy _ _ _
    filter_upwards [ae_freeze_mem (f := fun z => energy w (impose u N z)) N hc hA ih (u N)] with z
      hz
    have hx : impose u (N+1) z = impose u N (Function.update z N (u N)) := by
      funext j
      by_cases hj : j = N
      · subst j;simp [impose]
      simp only [impose,Function.update_of_ne hj,show j < N+1 ↔ j < N by omega]
    rw [hx]
    exact hz

end NonparametricBayes.AdaptiveCredibleBall
