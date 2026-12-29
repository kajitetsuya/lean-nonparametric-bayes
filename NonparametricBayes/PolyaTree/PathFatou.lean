/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PathConvergence
public import NonparametricBayes.PolyaTree.InverseSupport

/-! # Passing integrated bounds to path densities
GV (2017), Theorem 7.1, pp. 165–166. Radon–Nikodym versions
need not be jointly measurable for these one-sided estimates.
The order of the two almost-everywhere quantifiers matters.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {ν : Measure Ω} {P : Measure X}

theorem iterated_fatou_le {f : ℕ → Ω → X → ℝ≥0∞} {g : Ω → X → ℝ≥0∞}
    (hm : ∀ n, Measurable (Function.uncurry (f n)))
    (h : ∀ᵐ u ∂ν, ∀ᵐ x ∂P, Tendsto (fun n => f n u x) atTop (𝓝 (g u x)))
    {B : ℝ≥0∞} (hb : ∃ᶠ n in atTop, (∫⁻ u, ∫⁻ x, f n u x ∂P ∂ν) ≤ B)
    [SFinite P] :
    (∫⁻ u, ∫⁻ x, g u x ∂P ∂ν) ≤ B := by
  have hv (n) : Measurable (fun u => ∫⁻ x, f n u x ∂P) := (hm n).lintegral_prod_right
  refine le_trans (lintegral_mono_ae ?_)
    ((lintegral_liminf_le hv).trans (liminf_le_of_frequently_le' hb))
  filter_upwards [h] with u hu
  have hf (n) : Measurable (f n u) := (hm n).comp measurable_prodMk_left
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hf)
  exact hu.mono fun x hx => hx.liminf_eq.ge

theorem tendsto_const_div_ennreal {a : ℝ≥0∞} (ha : a ≠ ∞)
    {z : ℕ → ℝ≥0∞} {b : ℝ≥0∞} (h : Tendsto z atTop (𝓝 b)) :
    Tendsto (fun n => a/z n) atTop (𝓝 (a/b)) := by
  by_cases h0 : a = 0
  · simp [h0]
  simp only [div_eq_mul_inv]
  exact ENNReal.Tendsto.mul tendsto_const_nhds (Or.inl h0) (tendsto_inv_iff.2 h) (Or.inr ha)

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {μ T : Measure (ℕ → A)} [IsProbabilityMeasure μ] [IsProbabilityMeasure T]
    {K : Kernel Ω (ℕ → A)} [IsMarkovKernel K]

theorem reciprocal_path_le (ha : T ≪ μ) (hk : ∀ᵐ u ∂ν, K u ≪ μ)
    {c : ℕ → ℝ≥0∞} (hc : ∀ n, c n ≠ ∞)
    (hcell : ∀ n x, c n * μ (pathCell x n) = 1)
    {s : Ω → (ℕ → A) → ℝ≥0∞} (hs : Measurable (Function.uncurry s)) (ht : ∀ u x, s u x ≠ ∞)
    {B : ℝ≥0∞} (hb : ∃ᶠ n in atTop,
      (∫⁻ u, ∫⁻ x, s u x / (c n * K u (pathCell x n)) ∂T ∂ν) ≤ B) :
    (∫⁻ u, ∫⁻ x, s u x / (K u).rnDeriv μ x ∂T ∂ν) ≤ B := by
  refine iterated_fatou_le (f := fun n u x => s u x / (c n * K u (pathCell x n)))
    (fun n => hs.div (measurable_const.mul (measurable_cell_mass K n))) ?_ hb
  filter_upwards [hk] with u hu
  filter_upwards [ha.ae_le (tendsto_path_density hu hc hcell)] with x hx
    using tendsto_const_div_ennreal (ht u x) hx

end NonparametricBayes
