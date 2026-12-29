/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.ExponentialThickness
public import NonparametricBayes.Dirichlet.DirichletProcess

/-! # Prior mass on partitions, including the singleton case
GV (2017), Lemma G.13, p. 568. The shape cap is independent of the
geometric condition k ε ≤ 1. This includes the source regime M ≥ 1.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem exists_dirichlet_prior_mass_all {A M : ℝ} (ha : 0 < A) (hm : 0 < M) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} [Fintype I] (a : I → ℝ≥0) (x : I → ℝ) {ε : ℝ},
      0 < ε → Fintype.card I * ε ≤ 1 →
      (∀ i, A * ε^b ≤ a i) → (∀ i, (a i : ℝ) ≤ M) →
      (∀ i, 0 ≤ x i) → (∑ i, x i = 1) →
      ENNReal.ofReal (Real.exp (-C * Fintype.card I * Real.log (1/ε))) ≤
        dirichletLaw a (thickRegion x ε (ε^2)) := by
  classical
  obtain ⟨C,hC,h⟩ := exists_dirichlet_prior_mass ha (le_max_right b 0) hm
  refine ⟨C,hC,?_⟩
  intro I _ a x ε he hk hl hu hx hs
  have hi : Nonempty I := by
    by_contra! he'
    simp at hs
  have hcard : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have he' : ε ≤ 1 := (le_mul_of_one_le_left he.le hcard).trans hk
  by_cases hd : ε ≤ 1/2
  · exact h a x ⟨he,hd⟩ hk (fun i => (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge he he' (le_max_left b 0)) ha.le).trans (hl i)) hu hx hs
  have hsmall : Fintype.card I ≤ 1 := by
    by_contra! hf
    have ht : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hf
    nlinarith
  obtain ⟨i⟩ := hi
  have : Subsingleton I := ⟨Fintype.card_le_one_iff.mp hsmall⟩
  have hsum (y : I → ℝ) (hy : ∑ j, y j = 1) (j : I) : y j = 1 := by
    rwa [Finset.sum_eq_single j (fun k _ hne => (hne (Subsingleton.elim k j)).elim)
      (fun hne => (hne (Finset.mem_univ j)).elim)] at hy
  have hp : 0 < a i := by
    have hh := lt_of_lt_of_le (by positivity : 0 < A * ε^b) (hl i)
    exact_mod_cast hh
  have hf : ∀ᵐ y ∂dirichletLaw a, y ∈ thickRegion x ε (ε^2) := by
    filter_upwards [dirichletLaw_onFace (show ∃ j, 0 < a j from ⟨i,hp⟩)] with y hy
    constructor
    · simp [hsum y hy.1, hsum x hs, he.le]
    · intro j
      rw [hsum y hy.1 j]
      nlinarith
  have hh : dirichletLaw a (thickRegion x ε (ε^2)) = 1 := by
    rw [← measure_univ (μ := dirichletLaw a)]
    exact measure_congr (ae_eq_univ.mpr hf)
  rw [hh, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
  have hlog := Real.log_nonneg (show 1 ≤ 1/ε from (le_div_iff₀ he).mpr (by simpa))
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) hlog

/-- A dimension-uniform lower bound for any finite measurable partition
of a Dirichlet process. It is enough to check the cell base masses. -/
theorem exists_process_prior_mass {A M : ℝ} (ha : 0 < A) (hm : 0 < M) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
      {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D], IsDirichletProcess α D →
      ∀ {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
      {f : X → I}, Measurable f → ∀ (x : I → ℝ) {ε : ℝ}, 0 < ε →
      Fintype.card I * ε ≤ 1 → (∀ i, A * ε^b ≤ α.real (f ⁻¹' {i})) →
      (∀ i, α.real (f ⁻¹' {i}) ≤ M) → (∀ i, 0 ≤ x i) → (∑ i, x i = 1) →
      ENNReal.ofReal (Real.exp (-C * Fintype.card I * Real.log (1/ε))) ≤
        D (partitionVector f ⁻¹' thickRegion x ε (ε^2)) := by
  obtain ⟨C,hC,h⟩ := exists_dirichlet_prior_mass_all ha hm b
  refine ⟨C,hC,?_⟩
  intro X _ α _ D _ hd I _ _ _ f hf x ε he hk hl hu hx hs
  rw [← Measure.map_apply (measurable_partitionVector hf) (measurableSet_thickRegion _ _ _),
    hd.2 I f hf]
  exact h (partitionShape f α) x he hk hl hu hx hs

end NonparametricBayes
