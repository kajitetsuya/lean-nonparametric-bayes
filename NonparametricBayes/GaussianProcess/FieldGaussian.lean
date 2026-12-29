/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.StationaryLaw
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-! # From finite characteristic functions to Gaussian processes
GV (2017), Definition 11.1, p. 310 and Theorem 11.57, p. 345.
Each dual projection has a normal law, including zero variance.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal Topology
namespace NonparametricBayes

theorem exists_dual_coordinates_eq {J : Type*} [Fintype J] (L : StrongDual ℝ (J → ℝ))
    {k : ℕ} (e : Fin k ≃ J) :
    ∃ t : Fin k → ℝ, ∀ z : J → ℝ, L z = ∑ i, t i*z (e i) := by
  classical
  refine ⟨fun i => L (Pi.single (e i) 1),fun z => ?_⟩
  have he : z = ∑ j, z j • (Pi.single j (1:ℝ) : J → ℝ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  have h := congrArg L he
  rw [map_sum,← e.sum_comp] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul,smul_eq_mul,mul_comm]

theorem gridVariance_scale_eq {k : ℕ} (K : Fin k → Fin k → ℝ) (t : Fin k → ℝ) (a : ℝ) :
    gridVariance K (fun i => a*t i) = gridVariance K t*a^2 := by
  simp only [gridVariance,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem squaredExp_positive {k : ℕ} (x t : Fin k → ℝ) :
    0 ≤ gridVariance (fun i j => squaredExp (x i) (x j)) t :=
  ge_of_tendsto (tendsto_rowEnergy x t)
    (.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem SquaredExpField.isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ → Ω → ℝ}
    (h : SquaredExpField P W) : IsGaussianProcess W P := by
  classical
  constructor
  intro S
  let f := fun ω => S.restrict (fun x => W x ω)
  have hf : Measurable f := Measurable.of_eval fun i => h.1 i.val
  refine ⟨hf.aemeasurable,isGaussian_of_map_eq_gaussianReal (μ := P.map f) ?_⟩
  intro L
  let e := (Fintype.equivFin (↥S)).symm
  obtain ⟨t,he⟩ := exists_dual_coordinates_eq L e
  let x := fun i => (e i).val
  let v : ℝ≥0 := ⟨_,squaredExp_positive x t⟩
  refine ⟨0,v,Measure.ext_of_charFun ?_⟩
  funext a
  rw [Measure.map_map L.measurable hf,charFun_apply_real,
    integral_map (L.measurable.comp hf).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    charFun_gaussianReal]
  refine Eq.trans ?_ ((h.2 _ x (fun i => a*t i)).trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun ω => by
      simp only [boxPhase,Function.comp_apply,he,mul_assoc]
      push_cast
      unfold f x
      simp [Finset.mul_sum,mul_comm,mul_left_comm])
  rw [gridVariance_scale_eq,Complex.ofReal_exp]
  push_cast
  change Complex.exp _ = Complex.exp (_ - (↑(gridVariance _ t) : ℂ) * _ / _)
  congr 1
  ring

theorem isGaussianProcess_stationaryDraw : IsGaussianProcess stationaryDraw featureLaw := by
  have := isProbabilityMeasure_featureLaw
  exact squaredExpField_featureLaw.isGaussianProcess

end NonparametricBayes
