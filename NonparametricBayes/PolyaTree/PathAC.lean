/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CellProjection
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Absolute continuity from expected cell energy
GV (2017), Theorem 3.16, pp. 44–45, and §3.7, p. 49.
A bounded liminf is enough. Only a second moment averaged over
the reference law and over the random tree is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes

theorem cell_scalar_le (n : ℕ) (r : ℝ≥0∞) :
    n * r ≤ r^2 + ENNReal.ofReal (Real.exp n) := by
  by_cases h : r = ∞
  · simp [h]
  have he : (n:ℝ)/2 ≤ Real.exp (n/2) := by linarith [Real.add_one_le_exp ((n:ℝ)/2)]
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)/2) he 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at ht
  have hu : (n:ℝ)*r.toReal ≤ r.toReal^2 + Real.exp n := by
    nlinarith [sq_nonneg (r.toReal-(n:ℝ)/2)]
  have hh := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_toReal h,
    ENNReal.ofReal_add (sq_nonneg _) (Real.exp_pos _).le,ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h] at hh
  exact hh

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {P μ : Measure (ℕ → A)} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

def cellEnergy (P μ : Measure (ℕ → A)) (c : ℕ → ℝ≥0∞) (k : ℕ) :=
  ∫⁻ x, (c k * P (pathCell x k))^2 ∂μ

theorem absolutelyContinuous_path_of_energy {c : ℕ → ℝ≥0∞} (hc : ∀ k, c k ≠ ∞)
    (hcell : ∀ k x, c k * μ (pathCell x k) = 1)
    (he : atTop.liminf (cellEnergy P μ c) < ∞) : P ≪ μ := by
  let B := atTop.liminf (cellEnergy P μ c) + 1
  have ht : B ≠ ∞ := ENNReal.add_ne_top.mpr ⟨he.ne,ENNReal.one_ne_top⟩
  have hh : ∃ᶠ k in atTop, cellEnergy P μ c k < B :=
    frequently_lt_of_liminf_lt (h := ENNReal.lt_add_right he.ne one_ne_zero)
  have hr : IsSetRing (measurableCylinders (fun _ : ℕ => A)) :=
    ⟨empty_mem_measurableCylinders _,fun _ _ => union_mem_measurableCylinders,
      fun _ _ => sdiff_mem_measurableCylinders⟩
  refine absolutelyContinuous_of_event_budget hr (univ_mem_measurableCylinders _)
      generateFrom_measurableCylinders.symm ht ?_
  intro S hS n
  have hs := MeasurableSet.of_mem_measurableCylinders hS
  obtain ⟨I,s,_,hI⟩ := (mem_measurableCylinders S).mp hS
  obtain ⟨k,hk,hk'⟩ := (hh.and_eventually (eventually_gt_atTop (I.sup id))).exists
  have hu : ∀ x y, y ∈ pathCell x k → (y ∈ S ↔ x ∈ S) := by
    intro x y hy
    have hi : I.restrict y = I.restrict x := by
      funext j
      exact hy j (lt_of_le_of_lt (Finset.le_sup (f := id) j.property) hk')
    rw [hI]
    change I.restrict y ∈ s ↔ I.restrict x ∈ s
    rw [hi]
  let d := fun x => c k * P (pathCell x k)
  rw [← pathCell_projection_eq k _ (hc k) (hcell k) hs hu,
      ← lintegral_const_mul' _ _ (by finiteness)]
  apply (lintegral_mono (fun x => cell_scalar_le n (d x))).trans
  rw [lintegral_add_right _ measurable_const,setLIntegral_const]
  exact add_le_add ((setLIntegral_le_lintegral _ _).trans hk.le) le_add_self

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem ae_absolutelyContinuous_path_liminf (K : Kernel Ω (ℕ → A)) [IsMarkovKernel K]
    {c : ℕ → ℝ≥0∞} (hc : ∀ k, c k ≠ ∞)
    (hcell : ∀ k x, c k * μ (pathCell x k) = 1)
    (h : atTop.liminf (fun k => ∫⁻ u, cellEnergy (K u) μ c k ∂ν) < ∞) :
    ∀ᵐ u ∂ν, K u ≪ μ := by
  have hm (k) : Measurable (fun z : Ω × (ℕ → A) => (c k * K z.1 (pathCell z.2 k))^2) :=
    (measurable_const.mul (measurable_cell_mass K k)).pow_const _
  let f := fun k u => cellEnergy (K u) μ c k
  have hf (k) : Measurable (f k) := (hm k).lintegral_prod_right'
  have hl := (lintegral_liminf_le (μ := ν) hf).trans_lt h
  have ha := ae_lt_top (Measurable.liminf hf) hl.ne
  filter_upwards [ha] with u hu using absolutelyContinuous_path_of_energy hc hcell hu

theorem ae_absolutelyContinuous_path (K : Kernel Ω (ℕ → A)) [IsMarkovKernel K]
    {c : ℕ → ℝ≥0∞} (hc : ∀ k, c k ≠ ∞)
    (hcell : ∀ k x, c k * μ (pathCell x k) = 1)
    {B : ℝ≥0∞} (hb : B ≠ ∞)
    (h : ∀ k x, (∫⁻ u, (c k * K u (pathCell x k))^2 ∂ν) ≤ B) :
    ∀ᵐ u ∂ν, K u ≪ μ := by
  have hm (k) : Measurable (fun z : Ω × (ℕ → A) => (c k * K z.1 (pathCell z.2 k))^2) :=
    (measurable_const.mul (measurable_cell_mass K k)).pow_const _
  let f := fun k u => cellEnergy (K u) μ c k
  have he (k) : (∫⁻ u, f k u ∂ν) ≤ B := by
    unfold f cellEnergy
    rw [lintegral_lintegral_swap (hm k).aemeasurable]
    exact (lintegral_mono (g := fun _ => B) (h k)).trans (by simp)
  exact ae_absolutelyContinuous_path_liminf K hc hcell
    ((liminf_le_of_frequently_le' (Frequently.of_forall he)).trans_lt (lt_top_iff_ne_top.mpr hb))

end NonparametricBayes
