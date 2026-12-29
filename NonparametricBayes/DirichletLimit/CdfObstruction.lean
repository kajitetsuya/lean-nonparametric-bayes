/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BridgeSeries
public import NonparametricBayes.Dirichlet.Sethuraman

/-! # An iid counterexample to both unrestricted cdf limits
GV (2017), Corollary 12.4, p. 365. At a point design the posterior cdf
and its posterior mean agree simultaneously at every threshold.
Their suprema are taken over all real thresholds.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

open scoped Topology

def pointBase (z : ℝ) (n : ℕ) := Measure.dirac z+∑ _i : Fin n, Measure.dirac z

theorem isFiniteMeasure_pointBase (z : ℝ) (n : ℕ) : IsFiniteMeasure (pointBase z n) := by
  unfold pointBase;infer_instance

attribute [local instance] isFiniteMeasure_pointBase

theorem point_base_support (z : ℝ) (n : ℕ) :
    pointBase z n {z}ᶜ = 0 ∧ pointBase z n univ ≠ 0 := by
  simp [pointBase,Measure.dirac_apply']

def displacement (Q : Measure (ProbabilityMeasure ℝ)) (p : ProbabilityMeasure ℝ) (x : ℝ) :=
  (p : Measure ℝ).real (Iic x) - ∫ q, (q : Measure ℝ).real (Iic x) ∂Q

def twoTail (Q : Measure (ProbabilityMeasure ℝ)) (n : ℕ) (t : ℝ) :=
  Q {p | t < √(n:ℝ)*(⨆ x, |displacement Q p x|)}

def oneTail (Q : Measure (ProbabilityMeasure ℝ)) (n : ℕ) (t : ℝ) :=
  Q {p | t < √(n:ℝ)*(⨆ x, displacement Q p x)}

theorem twoTail_eq_zero_and_oneTail_eq_zero (z : ℝ) (n : ℕ) {Q : Measure (ProbabilityMeasure ℝ)}
    [IsProbabilityMeasure Q] (hq : IsDirichletProcess (pointBase z n) Q)
    {t : ℝ} (ht : 0 < t) : twoTail Q n t = 0 ∧ oneTail Q n t = 0 :=
  point_tails Iic hq (point_base_support z n).1 _ ht

theorem exists_unrestricted_failure (z : ℝ) :
    ∃ Q : ℕ → ProbabilityMeasure (ProbabilityMeasure ℝ),
      (∀ n, IsDirichletProcess (pointBase z n) (Q n : Measure _)) ∧
      ∀ t : ℝ, 0 < t →
       (¬ Tendsto (fun n => twoTail (Q n) n t) atTop (𝓝 (ENNReal.ofReal (kolmogorov t)))) ∧
       (¬ Tendsto (fun n => oneTail (Q n) n t) atTop (𝓝 (ENNReal.ofReal (exp (-2*t^2))))) := by
  have he (n) := (existsUnique_dirichletProcess (pointBase z n) (point_base_support z n).2).exists
  choose Q hQ using he
  refine ⟨Q,hQ,fun t ht => ?_⟩
  have hz (n) := twoTail_eq_zero_and_oneTail_eq_zero z n (hQ n) ht
  constructor
  · simp_rw [fun n => (hz n).1]
    exact fun h => (ENNReal.ofReal_pos.mpr (kolmogorov_positive ht)).ne'
      (tendsto_nhds_unique h tendsto_const_nhds)
  simp_rw [fun n => (hz n).2]
  exact fun h => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    (tendsto_nhds_unique h tendsto_const_nhds)

end NonparametricBayes.BridgeLimit
