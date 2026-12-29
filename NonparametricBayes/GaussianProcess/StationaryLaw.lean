/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.StationaryPaths

/-! # Exact stationary finite-dimensional laws
GV (2017), Theorem 11.57, p. 345. Compute every characteristic
function by finite truncation and bounded convergence. Translation
of all times leaves the exponent unchanged.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
namespace NonparametricBayes
attribute [local instance] isProbabilityMeasure_featureLaw

variable {k : ℕ}

def featureContrast (x t : Fin k → ℝ) (j : ℕ) :=
  ∑ i, t i * gaussFeature (x i) j

theorem tendsto_rowEnergy (x t : Fin k → ℝ) :
    Tendsto (fun n : ℕ => rowEnergy (fun j : Fin n => featureContrast x t j.val))
      atTop (𝓝 (gridVariance (fun i j => squaredExp (x i) (x j)) t)) := by
  have he (n : ℕ) :
      rowEnergy (fun j : Fin n => featureContrast x t j.val) =
      ∑ i, ∑ l, t i*t l * ∑ j ∈ Finset.range n, gaussFeature (x i) j * gaussFeature (x l) j := by
    rw [rowEnergy,Fin.sum_univ_eq_sum_range (fun j => (featureContrast x t j)^2)]
    simp only [featureContrast,sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [he]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ =>
    ((hasSum_gaussFeature_mul_gaussFeature (x i) (x l)).tendsto_sum_nat).const_mul _

def featurePhase (x t : Fin k → ℝ) (n : ℕ) (z : ℕ → ℝ) :=
  boxPhase (fun j : Fin n => featureContrast x t j.val) (fun j => z j.val)

theorem integral_featureLaw_eq (x t : Fin k → ℝ) (n : ℕ) :
    (∫ z, featurePhase x t n z ∂featureLaw) =
      (↑(exp (-rowEnergy (fun j : Fin n => featureContrast x t j.val)/2)) : ℂ) := by
  let v := fun j : Fin n => featureContrast x t j.val
  have h := measurePreserving_prefix (gaussianReal 0 1) n
  have hm : Measurable (boxPhase v) := by unfold boxPhase;fun_prop
  have he := integral_map (μ := featureLaw) h.measurable.aemeasurable
    (f := boxPhase v) hm.aestronglyMeasurable
  rw [featureLaw,h.map_eq] at he
  exact he.symm.trans (integral_standardRows_eq v)

theorem tendsto_featurePhase (x t : Fin k → ℝ) {z : ℕ → ℝ} (hz : z ∈ featurePaths) :
    Tendsto (fun n => featurePhase x t n z) atTop
      (𝓝 (boxPhase t (fun i => stationaryDraw (x i) z))) := by
  have he (n : ℕ) : (∑ j : Fin n, featureContrast x t j.val*z j.val) =
      ∑ i, t i * ∑ j ∈ Finset.range n, gaussFeature (x i) j*z j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => featureContrast x t j*z j)]
    simp only [featureContrast,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    ((hasSum_gaussFeature_mul hz (x i)).tendsto_sum_nat).const_mul (t i)
  simp only [featurePhase,boxPhase,he,stationaryDraw,Set.indicator_of_mem hz]
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const Complex.I)

theorem squaredExpField_featureLaw : SquaredExpField featureLaw stationaryDraw := by
  refine ⟨measurable_stationaryDraw,?_⟩
  intro k x t
  have ht : Tendsto (fun n => ∫ z, featurePhase x t n z ∂featureLaw) atTop
      (𝓝 (∫ z, boxPhase t (fun i => stationaryDraw (x i) z) ∂featureLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_
      (integrable_const _) ?_ (ae_mem_featurePaths.mono fun _ hz => tendsto_featurePhase x t hz)
    · intro j
      unfold featurePhase boxPhase
      exact Measurable.aestronglyMeasurable (by fun_prop)
    exact fun _ => ae_of_all _ fun _ => (boxPhase_norm _ _).le
  simp_rw [integral_featureLaw_eq] at ht
  exact tendsto_nhds_unique ht (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_rowEnergy x t).neg.div_const 2).rexp)

theorem SquaredExpField.translation_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → ℝ} (h : SquaredExpField P W)
    (x t : Fin k → ℝ) (a : ℝ) :
    (∫ z, boxPhase t (fun i => W (x i+a) z) ∂P) =
      ∫ z, boxPhase t (fun i => W (x i) z) ∂P := by
  rw [h.2 k (fun i => x i+a) t,h.2 k x t]
  simp only [squaredExp,add_sub_add_right_eq_sub]

end NonparametricBayes
