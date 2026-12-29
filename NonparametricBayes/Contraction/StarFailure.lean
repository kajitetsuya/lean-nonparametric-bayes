/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.StarTests
public import NonparametricBayes.Contraction.LocalBands
public import NonparametricBayes.Divergence.PriorMass

/-! # Finite rows with no contraction
GV (2017), Theorem 8.19 and equations (8.17)–(8.21), p. 207.
A witness containing only the truth suffices for the printed prior
ratio, so enlarging it to the actual KL neighborhood is harmless.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.TwoMetricCounterexample
open NonparametricBayes.Hellinger
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]

theorem finiteKL_laws_and_toReal_kl_eq_zero (P : Measure X) [IsProbabilityMeasure P] (x₀ : X) :
    ∀ θ ∈ ({origin} : Set (Bool ⊕ X)), FiniteKL P (laws P x₀ θ) ∧
      (kl P (laws P x₀ θ)).toReal = 0 := by
  intro θ h
  rw [mem_singleton_iff.mp h]
  change FiniteKL P P ∧ (kl P P).toReal = 0
  simp [FiniteKL,kl,InformationTheory.klDiv_self]

theorem measure_prior_band_le (P : Measure X) [IsProbabilityMeasure P] {W : Set (Bool ⊕ X)}
    (hw : origin ∈ W) {r v : ℝ} (hv : 1 ≤ v) (j : ℕ) (hj : 2 ≤ j) :
    prior P (band univ distance (j*r)) ≤ prior P W *
      ENNReal.ofReal (Real.exp (v*j^2/2)) := by
  have hm : prior P {origin} ≤ prior P W := measure_mono (singleton_subset_iff.mpr hw)
  rw [measure_prior_singleton_eq] at hm
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hs : 2 ≤ v*(j:ℝ)^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg (j:ℝ))]
  refine prob_le_one.trans (le_trans ?_ (mul_le_mul' hm le_rfl))
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2),← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (v*j^2/2)])

omit [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X] in
theorem exists_entropy {v : ℝ} (hv : 1 ≤ v) {s : ℝ} (hs : 0 < s) :
    ∃ F : Finset (Bool ⊕ X), (F.card:ℝ) ≤ Real.exp v ∧
      (∀ x ∈ F, distance x < 2*s) ∧
      StrictNet {x | distance x < 2*s} coverMetric (s/2) F := by
  obtain ⟨F,hF,h1,h2⟩ := exists_cheap_net (X := X) hs
  have hh : (F.card:ℝ) ≤ 2 := by exact_mod_cast hF
  exact ⟨F,by linarith [Real.add_one_le_exp v],h1,h2⟩

theorem measure_uniformOn_ne_zero [Nonempty X] (x : X) : uniformOn univ {x} ≠ 0 := by
  rw [uniformOn_univ,Measure.count_singleton]
  exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero,ENNReal.natCast_ne_top _⟩

theorem le_bad_mass [Nonempty X] (x₀ : X) {R : Kernel X (Bool ⊕ X)} [IsMarkovKernel R]
    (hr : IsPosterior (prior (uniformOn univ)) (laws (uniformOn univ) x₀) R)
    (x : X) :
    ENNReal.ofReal (1/2) ≤ R x {θ | 1/2 ≤ distance θ} := by
  have hh := measure_singleton_origin_eq hr (measure_uniformOn_ne_zero x)
  have he : ({origin} : Set (Bool ⊕ X))ᶜ ⊆ {θ | 1/2 ≤ distance θ} := by
    rintro (b|y) hy
    · cases b
      · exact (distance_eq (X := X)).ge
      exact (hy rfl).elim
    change 1/2 ≤ distance (.inr y)
    rw [distance_eq_one];norm_num
  refine le_trans ?_ (measure_mono he)
  rw [prob_compl_eq_one_sub (measurableSet_all_events _),hh,← half_add_half_eq_one,
      ENNReal.add_sub_cancel_right
    ENNReal.ofReal_ne_top]

end NonparametricBayes.TwoMetricCounterexample
