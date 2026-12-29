/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! # Total variation under a common reference
GV (2017), Lemma B.1, pp. 517–518. Mathlib's tvDist is the L¹
distance of the densities, without a half. No domination between
the two inputs is needed.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {P Q M : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite M]

theorem restrict_le_of_density_le (hp : P ≪ M) (hq : Q ≪ M) {s : Set X}
    (hs : MeasurableSet s) (h : ∀ x ∈ s, P.rnDeriv M x ≤ Q.rnDeriv M x) :
    P.restrict s ≤ Q.restrict s := by
  apply Measure.le_iff.mpr
  intro t ht
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht, ← Measure.setLIntegral_rnDeriv hp,
    ← Measure.setLIntegral_rnDeriv hq]
  exact setLIntegral_mono' (ht.inter hs) fun x hx => h x hx.2

theorem isHahnDecomposition_setOf_le_rnDeriv (hp : P ≪ M) (hq : Q ≪ M) :
    IsHahnDecomposition P Q {x | P.rnDeriv M x ≤ Q.rnDeriv M x} := by
  have hm := measurableSet_le (Measure.measurable_rnDeriv P M) (Measure.measurable_rnDeriv Q M)
  exact ⟨hm,restrict_le_of_density_le hp hq hm (fun _ hx => hx),
    restrict_le_of_density_le hq hp hm.compl (fun _ hx => le_of_not_ge hx)⟩

theorem tvDist_eq (hp : P ≪ M) (hq : Q ≪ M) :
    tvDist P Q = ∫ x, |(P.rnDeriv M x).toReal - (Q.rnDeriv M x).toReal| ∂M := by
  let s := {x | P.rnDeriv M x ≤ Q.rnDeriv M x}
  have hh : IsHahnDecomposition P Q s := isHahnDecomposition_setOf_le_rnDeriv hp hq
  have hi : Integrable (fun x => (P.rnDeriv M x).toReal) M := Measure.integrable_toReal_rnDeriv
  have hj : Integrable (fun x => (Q.rnDeriv M x).toReal) M := Measure.integrable_toReal_rnDeriv
  have hu : Integrable (fun x => |(P.rnDeriv M x).toReal - (Q.rnDeriv M x).toReal|) M := (hi.sub hj).abs
  rw [hh.tvDist_eq, ← integral_add_compl hh.measurableSet hu,
    ← Measure.setIntegral_toReal_rnDeriv hq, ← Measure.setIntegral_toReal_rnDeriv hp,
    ← Measure.setIntegral_toReal_rnDeriv hp, ← Measure.setIntegral_toReal_rnDeriv hq,
    ← integral_sub hj.integrableOn hi.integrableOn, ← integral_sub hi.integrableOn hj.integrableOn]
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hh.measurableSet, ae_restrict_of_ae (Measure.rnDeriv_ne_top Q M)]
      with x hx hq'
    have he := ENNReal.toReal_mono hq' (show P.rnDeriv M x ≤ Q.rnDeriv M x from hx)
    simp only [abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hh.measurableSet.compl, ae_restrict_of_ae (Measure.rnDeriv_ne_top P M)]
      with x hx hp'
    have he := ENNReal.toReal_mono hp' (show Q.rnDeriv M x ≤ P.rnDeriv M x from le_of_not_ge hx)
    exact (abs_of_nonneg (sub_nonneg.mpr he)).symm

end NonparametricBayes
