/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ExponentialCenter
public import NonparametricBayes.Dirichlet.GammaVector
public import NonparametricBayes.PolyaTree.NormalQuantiles
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # A quantile central limit theorem for gamma cells
Castillo (2017), Theorem 3, pp. 2080–2081. The integer-shape
part is the random count. A common uniform couples every
standardized count law to the same limiting standard normal.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology NNReal
namespace NonparametricBayes

def centeredErlang (k : ℕ) := (gammaCell k).map (fun x : ℝ => x-k)

theorem centeredErlang_probability (k : ℕ) : IsProbabilityMeasure (centeredErlang k) :=
  ⟨by rw [centeredErlang,Measure.map_apply (by fun_prop) .univ,preimage_univ,measure_univ]⟩

attribute [local instance] centeredErlang_probability

theorem centeredErlang_succ (k : ℕ) :
    centeredErlang (k+1) = centeredErlang k ∗ (gammaCell 1).map (fun x : ℝ => x-1) := by
  rw [centeredErlang,centeredErlang,Measure.conv,Measure.map_prod_map _ _
    (by fun_prop) (by fun_prop)]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [← gammaCell_add,
    Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  change z.1+z.2-((k:ℝ)+1) = z.1-k+(z.2-1)
  ring

theorem centeredErlang_charFun (k : ℕ) (t : ℝ) :
    charFun (centeredErlang k) t =
      charFun ((gammaCell 1).map (fun x : ℝ => x-1)) t ^ k := by
  induction k with
  | zero => simp [centeredErlang,gammaCell,charFun_dirac]
  | succ k ih => rw [centeredErlang_succ,charFun_conv,ih,pow_succ]

def scaledErlang (k : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(centeredErlang k).map ((√(k:ℝ))⁻¹ * ·),
    ⟨by rw [Measure.map_apply (by fun_prop) .univ,preimage_univ,measure_univ]⟩⟩

theorem scaledErlang_limit :
    Tendsto scaledErlang atTop (𝓝 (⟨gaussianReal 0 1,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have h := tendsto_charFun_inv_sqrt_mul_pow (P := gammaCell 1)
    (X := fun x => x-1) (by fun_prop) exponential_centered.1 exponential_centered.2 t
  change Tendsto (fun k : ℕ => charFun ((centeredErlang k).map ((√(k:ℝ))⁻¹ * ·)) t)
    atTop (𝓝 (charFun (gaussianReal 0 1) t))
  simp_rw [charFun_map_mul,centeredErlang_charFun]
  simpa [charFun_gaussianReal,neg_div] using h

def erlangDraw (k : ℕ) (u : ℝ) := (k:ℝ)+√(k:ℝ)*inverseCDF (scaledErlang k) u

theorem measurable_erlangDraw (k : ℕ) : Measurable (erlangDraw k) :=
  measurable_const.add (measurable_const.mul (measurable_inverseCDF _))

theorem erlangDraw_law (k : ℕ) : openUniform.map (erlangDraw k) = gammaCell k := by
  let f := fun y : ℝ => (k:ℝ)+√(k:ℝ)*y
  rw [show erlangDraw k = f ∘ inverseCDF (scaledErlang k) from rfl,
    ← Measure.map_map (show Measurable f by unfold f;fun_prop) (measurable_inverseCDF _),
    inverseCDF_law]
  by_cases hk : k = 0
  · subst k
    have hi := openUniform_probability
    simp [f,gammaCell]
  have hp : 0 < (k:ℝ) := by positivity
  change ((centeredErlang k).map ((√(k:ℝ))⁻¹ * ·)).map f = _
  rw [centeredErlang,Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by unfold f;fun_prop) (by fun_prop)]
  have he : (f ∘ ((√(k:ℝ))⁻¹ * ·)) ∘ (fun x : ℝ => x-k) = id := by
    funext x
    simp only [f,Function.comp_apply,id_eq,← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr hp).ne',
      one_mul,add_sub_cancel]
  rw [he,Measure.map_id]

theorem erlangDraw_limit {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun k : ℕ => inverseCDF (scaledErlang k) u) atTop
      (𝓝 (inverseCDF (gaussianReal 0 1) u)) :=
  inverseCDF_normal_limit scaledErlang_limit hu

end NonparametricBayes
