/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.MovingCenter

/-! # Three lower bounds under the external sampling law
Han, arXiv:1704.07513v3, Theorem 2.3, (2.9)–(2.11), PDF pp. 7–8.
The comparator is the smallest model. No selection of a posterior
version on a null set enters these estimates.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LatticeCounterexample

attribute [local instance] isProbabilityMeasure_shiftLaw

variable {N : ℕ} {n p : ℝ}

theorem le_center_risk (hN : 0 < N) (hn : 0 ≤ n) (he : exp n ≤ N)
    (hp : 1/2 ≤ p) (hu : p ≤ 1) :
    1/9 ≤ ∫ x, (loss N (center p n x) 0)^2 ∂sample N n 0 := by
  obtain ⟨hi,hh⟩ := average_floor hN hn he hp hu
  rw [sample_eq_shiftLaw] at hi hh ⊢
  have hm : Measurable fun x : Row N => loss N (center p n x) 0 :=
    (loss_continuous N).measurable.comp
      ((center_measurable N n (by linarith) hu).prodMk measurable_const)
  have hj : Integrable (fun x : Row N => (loss N (center p n x) 0)^2) (shiftLaw 0) := by
    refine (integrable_const (2+2*(N:ℝ))).mono' (hm.pow_const 2).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (center_bounds hN hp hu n x).2
  have ht := integral_mono ((hi.const_mul (2/3)).sub (integrable_const (1/9:ℝ))) hj (by
    intro x
    change 2/3*binaryWeight p (average N n x)-1/9 ≤ (loss N (center p n x) 0)^2
    nlinarith [(center_bounds hN hp hu n x).1,sq_nonneg (binaryWeight p (average N n x)-1/3)])
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at ht
  linarith

theorem le_outside_risk (hN : 0 < N) (hn : 0 ≤ n) (he : exp n ≤ N)
    (hp : 1/2 ≤ p) (hu : p ≤ 1) {A : Set Signal} (ha : MeasurableSet A)
    (hz : (0:Signal) ∉ A) (hl : ∀ i, live N i ∈ A) :
    1/3 ≤ ∫ x, (posterior p n x).real A ∂sample N n 0 := by
  simp_rw [measureReal_posterior_eq_binaryWeight (by linarith : 0 ≤ p) hu n _ ha hz hl]
  exact (average_floor hN hn he hp hu).2

theorem boundary_risk (hN : 0 < N) (hn : 0 ≤ n) (he : exp n ≤ N)
    {t : ℝ} (ht : 2 ≤ t) (m : Label) (hm : m.1 < N) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 4) :
    let b := weight t N (heavy N)
    let P := sample N n 0
    (1/3 ≤ ∫ x, (posterior b n x).real {f | r < (loss N f 0)^2} ∂P) ∧
    (1/3 ≤ ∫ x, (posterior b n x).real (model m)ᶜ ∂P) ∧
    (1/9 ≤ ∫ x, (loss N (center b n x) 0)^2 ∂P) := by
  intro b P
  obtain ⟨hp,hu⟩ := heavy_weight ht N
  refine ⟨le_outside_risk hN hn he hp hu ?_ ?_ ?_,
    le_outside_risk hN hn he hp hu (measurableSet_model m).compl
      (not_not.mpr (truth_mem m)) (live_notMem_model m hm),le_center_risk hN hn he hp hu⟩
  · have hh : Measurable fun f => loss N f 0 :=
      (loss_continuous N).measurable.comp (measurable_id.prodMk measurable_const)
    exact measurableSet_lt measurable_const (hh.pow_const 2)
  · simp [loss_self,hr.1]
  intro i
  simp only [mem_ofPred_eq,loss_eq_two]
  linarith [hr.2]

end NonparametricBayes.LatticeCounterexample
