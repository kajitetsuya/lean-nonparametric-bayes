/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletProcess
public import Mathlib.MeasureTheory.Measure.Prod

/-! # A measurable sampler adding mass at a point
For the Dirichlet process update in GV (2017), Theorem 4.6, p. 62.
The kernel construction can also be used for arbitrary independent innovations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Push a fixed innovation distribution through a parameterized sampler. -/
def samplerKernel (μ : Measure Y) [SFinite μ] (F : X → Y → Z)
    (h : Measurable (Function.uncurry F)) : Kernel X Z where
  toFun x := μ.map (F x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hf (x : X) : Measurable (F x) := h.comp (measurable_const.prodMk measurable_id)
    simp only [Measure.map_apply (hf _) hs]
    exact measurable_measure_prodMk_left (ν := μ) (h hs)

instance (μ : Measure Y) [IsProbabilityMeasure μ] (F : X → Y → Z)
    (h : Measurable (Function.uncurry F)) : IsMarkovKernel (samplerKernel μ F h) where
  isProbabilityMeasure x := by
    have hf : Measurable (F x) := h.comp (measurable_const.prodMk measurable_id)
    change IsProbabilityMeasure (μ.map (F x))
    exact ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- An observation, an old probability measure with mass t, and an
increment u yield the convex combination with the observed point. -/
def reinforce (x : X) (z : (ProbabilityMeasure X × ℝ) × ℝ) : ProbabilityMeasure X :=
  if h : 0 < z.1.2 ∧ 0 ≤ z.2 then
    ⟨ENNReal.ofReal (z.1.2 / (z.1.2 + z.2)) • (z.1.1 : Measure X) +
      ENNReal.ofReal (z.2 / (z.1.2 + z.2)) • Measure.dirac x, ⟨by
        have hp := add_pos_of_pos_of_nonneg h.1 h.2
        simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add (div_nonneg h.1.le hp.le) (div_nonneg h.2 hp.le),
          ← add_div, div_self hp.ne', ENNReal.ofReal_one]⟩⟩
  else z.1.1

theorem reinforce_coe (x : X) (z : (ProbabilityMeasure X × ℝ) × ℝ)
    (h : 0 < z.1.2 ∧ 0 ≤ z.2) :
    (reinforce x z : Measure X) =
      ENNReal.ofReal (z.1.2 / (z.1.2 + z.2)) • (z.1.1 : Measure X) +
      ENNReal.ofReal (z.2 / (z.1.2 + z.2)) • Measure.dirac x := by
  simp [reinforce, h.1, h.2]

theorem measurable_reinforce : Measurable (Function.uncurry (reinforce (X := X))) := by
  let W := X × (ProbabilityMeasure X × ℝ) × ℝ
  refine Measurable.subtype_mk (f := fun w : W => (reinforce w.1 w.2 : Measure X))
    (h := fun w => (reinforce w.1 w.2).property) ?_
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let t := fun w : W => w.2.1.2
  let u := fun w : W => w.2.2
  let P := fun w : W => (w.2.1.1 : Measure X) s
  let q := fun w : W => Measure.dirac w.1 s
  have ht : Measurable t := measurable_snd.fst.snd
  have hu : Measurable u := measurable_snd.snd
  have hp : Measurable P := (Measure.measurable_coe hs).comp
    (measurable_subtypeVal.comp measurable_snd.fst.fst)
  have hq : Measurable q := (Measure.measurable_coe hs).comp
    (Measure.measurable_dirac.comp measurable_fst)
  have he : (fun w : W => (reinforce w.1 w.2 : Measure X) s) =
      fun w => if 0 < t w ∧ 0 ≤ u w then
        ENNReal.ofReal (t w / (t w + u w)) * P w +
        ENNReal.ofReal (u w / (t w + u w)) * q w else P w := by
    funext w
    by_cases h : 0 < w.2.1.2 ∧ 0 ≤ w.2.2 <;>
      simp [reinforce, t, u, h, P, q]
  rw [he]
  exact Measurable.ite ((measurableSet_lt measurable_const ht).inter
    (measurableSet_le measurable_const hu)) (((ht.div (ht.add hu)).ennreal_ofReal.mul hp).add
      ((hu.div (ht.add hu)).ennreal_ofReal.mul hq)) hp

end NonparametricBayes
