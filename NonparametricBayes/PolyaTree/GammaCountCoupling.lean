/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ErlangLimit

/-! # Gamma laws with a fixed prior shape and increasing count
Castillo (2017), Theorem 3, pp. 2080–2081. The coupling is
pointwise on the open uniform interval for every count sequence
with a positive limiting sampling frequency.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology NNReal
namespace NonparametricBayes

def gammaUniformLaw (a : ℝ≥0) := (gammaCell a).prod openUniform

def countDraw (k : ℕ) (z : ℝ × ℝ) := z.1+erlangDraw k z.2

def normalCoordinate (z : ℝ × ℝ) := inverseCDF (gaussianReal 0 1) z.2

theorem isProbabilityMeasure_gammaUniformLaw (a : ℝ≥0) :
    IsProbabilityMeasure (gammaUniformLaw a) := by
  have hi := isProbabilityMeasure_openUniform
  unfold gammaUniformLaw
  infer_instance

theorem measurable_countDraw : Measurable (Function.uncurry countDraw) := by
  refine measurable_from_prod_countable_right fun k => ?_
  exact measurable_fst.add ((measurable_erlangDraw k).comp measurable_snd)

theorem map_countDraw_eq_gammaCell (a : ℝ≥0) (k : ℕ) :
    (gammaUniformLaw a).map (countDraw k) = gammaCell (a+k) := by
  have hi := isProbabilityMeasure_openUniform
  rw [← map_fst_eq_gammaCell,← map_erlangDraw_eq_gammaCell,← Measure.map_id (μ := gammaCell a),
    Measure.map_prod_map _ _ measurable_id (measurable_erlangDraw k),
    Measure.map_map (by fun_prop) (measurable_id.prodMap (measurable_erlangDraw k))]
  rfl

theorem measurable_normalCoordinate : Measurable normalCoordinate :=
  (measurable_inverseCDF _).comp measurable_snd

theorem map_normalCoordinate_eq_gaussianReal_zero (a : ℝ≥0) :
    (gammaUniformLaw a).map normalCoordinate = gaussianReal 0 1 := by
  have hi := isProbabilityMeasure_openUniform
  rw [show normalCoordinate = (inverseCDF (gaussianReal 0 1)) ∘ Prod.snd from rfl,
    ← Measure.map_map (measurable_inverseCDF _) measurable_snd,gammaUniformLaw,
    ← Measure.snd,Measure.snd_prod,map_inverseCDF_eq]

theorem ae_gammaUniformLaw_good_mem_Ioo (a : ℝ≥0) : ∀ᵐ z ∂gammaUniformLaw a, z.2 ∈ Ioo (0:ℝ) 1 := by
  have hi := isProbabilityMeasure_openUniform
  have h : ∀ᵐ u ∂openUniform, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  exact Measure.quasiMeasurePreserving_snd.ae h

theorem tendsto_counts_grow {k : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 p)) : Tendsto k atTop atTop := by
  have he := hk.pos_mul_atTop hp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)

theorem tendsto_countDraw {k : ℕ → ℕ} {p : ℝ} (hp : 0 < p)
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 p))
    (a : ℝ≥0) {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => (countDraw (k n) z-((a:ℝ)+k n))/√(n:ℝ)) atTop
      (𝓝 (√p*normalCoordinate z)) := by
  have h₀ : Tendsto (fun n : ℕ => (z.1-a)/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h₁ := (tendsto_erlangDraw hz).comp (tendsto_counts_grow hp hk)
  have hh := h₀.add (hk.sqrt.mul h₁)
  rw [zero_add] at hh
  refine hh.congr fun n => ?_
  simp only [Function.comp_apply,Real.sqrt_div (Nat.cast_nonneg _),countDraw,erlangDraw]
  ring

end NonparametricBayes
