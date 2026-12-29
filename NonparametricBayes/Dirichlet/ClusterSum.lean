/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DPProduct

/-! # Computing a Dirichlet-mixture posterior without random measures
GV (2017), Proposition 5.2, pp. 103–104. Unroll a partition by
deleting the first label. A new singleton contributes its base
integral. For a nonsingleton, each remaining member can be the
parent of the deleted label.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] {n : ℕ}

def dpScale (a : ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 1
  | k+1 => dpScale a k * (a+k)

theorem dpScale_mem_Ioo_zero {a : ℝ≥0∞} (ha : a ∈ Ioo (0:ℝ≥0∞) ∞) (n : ℕ) :
    dpScale a n ∈ Ioo (0:ℝ≥0∞) ∞ := by
  induction n with
  | zero => exact ⟨zero_lt_one,ENNReal.one_lt_top⟩
  | succ k ih =>
    exact ⟨pos_iff_ne_zero.mpr (mul_ne_zero ih.1.ne' (ne_of_gt (ha.1.trans_le le_self_add))),
      ENNReal.mul_lt_top ih.2 (ENNReal.add_lt_top.mpr ⟨ha.2,by finiteness⟩)⟩

def clusterSum (α : Measure X) : (n : ℕ) → (Fin n → X → ℝ≥0∞) → ℝ≥0∞
  | 0, _ => 1
  | k+1, f =>
    (∫⁻ x, f 0 x ∂α) * clusterSum α k (fun j => f j.succ) +
    ∑ i : Fin k, clusterSum α k (joinFactor (f 0) (fun j => f j.succ) i)

theorem IsDirichletProcess.cluster_sum (h : IsDirichletProcess α D)
    {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    clusterSum α n f = dpScale (α univ) n * ∫⁻ p, dpProduct f p ∂D := by
  induction n with
  | zero => simp [clusterSum,dpScale,dpProduct]
  | succ k ih =>
    let g := fun j : Fin k => f j.succ
    have hg (j) : Measurable (g j) := hf j.succ
    have he : Fin.cons (f 0) g = f := by
      ext j
      cases j using Fin.cases <;> simp [g]
    have hu := h.product_delete_eq (hf 0) hg
    rw [he] at hu
    rw [clusterSum,dpScale,mul_assoc,hu,mul_add,mul_left_comm _ (∫⁻ x, f 0 x ∂α),
      Finset.mul_sum]
    exact congrArg₂ (· + ·) (congrArg (_ * ·) (ih hg))
      (Finset.sum_congr rfl fun i _ => ih (joinFactor_measurable (hf 0) hg i))

theorem IsDirichletProcess.lintegral_weightedUpdate_eq_clusterSum (h : IsDirichletProcess α D)
    {f : Fin n → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    (hz : (∫⁻ p, dpProduct f p ∂D) ∈ Ioo (0:ℝ≥0∞) ∞)
    (F : Measure (ProbabilityMeasure X)) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p, ∫⁻ x, g x ∂(p : Measure X) ∂weightedUpdate D (dpProduct f) F) =
      clusterSum α (n+1) (Fin.cons g f) / ((α univ+n) * clusterSum α n f) := by
  have hall (i) : Measurable ((Fin.cons g f : Fin (n+1) → X → ℝ≥0∞) i) := by
    cases i using Fin.cases with
    | zero => simpa using hg
    | succ j => simpa using hf j
  have he : (fun p : ProbabilityMeasure X => dpProduct f p * ∫⁻ x, g x ∂(p : Measure X)) =
      dpProduct (Fin.cons g f) := by
    funext p
    simp only [dpProduct,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [mul_comm]
  have hs := dpScale_mem_Ioo_zero (a := α univ) ⟨pos_iff_ne_zero.mpr h.1,measure_lt_top _ _⟩ (n+1)
  rw [weightedUpdate,ite_eq_left hz,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul D (dpProduct_measurable hf)
      (g := fun p => ∫⁻ x, g x ∂(p : Measure X)) (hg.lintegral_kernel (κ := sampleOnce X))]
  simp only [Pi.mul_apply]
  rw [he,h.cluster_sum hall,h.cluster_sum hf,← mul_assoc (α univ + n),
    mul_comm (α univ+n) (dpScale (α univ) n),
    show dpScale (α univ) n * (α univ+n) = dpScale (α univ) (n+1) from rfl,
    ENNReal.mul_div_mul_left _ _ hs.1.ne' hs.2.ne,ENNReal.div_eq_inv_mul]

end NonparametricBayes
