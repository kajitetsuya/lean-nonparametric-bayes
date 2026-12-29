/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Uniform convergence of monotone functions
Pólya's theorem on a bounded interval: monotone functions that converge pointwise to a continuous function converge uniformly. Used for GV (2017), Theorem 13.23, p. 417.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace NonparametricBayes.MonotoneUniform

theorem eventually_polya_le {ι : Type*} {l : Filter ι} {a b : ℝ} (hab : a ≤ b) {f : ι → ℝ → ℝ}
    {F : ℝ → ℝ} (hf : ∀ n, MonotoneOn (f n) (Icc a b)) (hF : ContinuousOn F (Icc a b))
      (h : ∀ t ∈ Icc a b, Tendsto (fun n => f n t) l (𝓝 (F t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ t ∈ Icc a b, |f n t-F t| ≤ ε := by
  have h₁ := isCompact_Icc.uniformContinuousOn_of_continuous hF
  obtain ⟨δ,hδ,h₂⟩ := Metric.uniformContinuousOn_iff.mp h₁ (ε/2) (half_pos hε)
  let g (k : ℕ) : ℝ := min b (a+k*(δ/2))
  have hg (k : ℕ) : g k ∈ Icc a b := ⟨le_min hab (by have : 0 ≤ (k : ℝ)*(δ/2) := by positivity
                                                     linarith),min_le_left _ _⟩
  let K := ⌈(b-a)/(δ/2)⌉₊
  have h₃ : ∀ᶠ n in l, ∀ k ∈ Finset.range (K+2), |f n (g k)-F (g k)| < ε/2 := by
    refine (Finset.eventually_all _).mpr fun k _ => ?_
    have h₄ := Metric.tendsto_nhds.mp (h (g k) (hg k)) (ε/2) (half_pos hε)
    simpa only [Real.dist_eq] using h₄
  filter_upwards [h₃] with n hn t ht
  let k := ⌊(t-a)/(δ/2)⌋₊
  have hd : 0 < δ/2 := half_pos hδ
  have hq : 0 ≤ (t-a)/(δ/2) := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have k₁ : (k : ℝ)*(δ/2) ≤ t-a := (le_div_iff₀ hd).mp (Nat.floor_le hq)
  have k₂ : t-a < ((k : ℝ)+1)*(δ/2) := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hk : k ≤ K := by
    have h₅ : k ≤ ⌊(b-a)/(δ/2)⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [ht.2]) hd.le)
    exact h₅.trans (Nat.floor_le_ceil _)
  have l₁ : g k ≤ t := (min_le_right _ _).trans (by linarith)
  have l₂ : t ≤ g (k+1) := le_min ht.2 (by push_cast; linarith)
  have l₃ : a+k*(δ/2) ≤ b := by linarith [ht.2]
  have l₄ : g k = a+k*(δ/2) := min_eq_right l₃
  have l₅ : g (k+1) ≤ a+(k+1)*(δ/2) := (min_le_right _ _).trans (by push_cast; rfl)
  have u₁ : |F (g k)-F t| < ε/2 := by
    have := h₂ (g k) (hg k) t ht (by rw [Real.dist_eq,abs_lt]; constructor <;> rw [l₄] <;> linarith)
    rwa [Real.dist_eq] at this
  have u₂ : |F (g (k+1))-F t| < ε/2 := by
    have := h₂ (g (k+1)) (hg (k+1)) t ht (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rwa [Real.dist_eq] at this
  have v₁ := abs_lt.mp (hn k (Finset.mem_range.mpr (by omega)))
  have v₂ := abs_lt.mp (hn (k+1) (Finset.mem_range.mpr (by omega)))
  have w₁ := hf n (hg k) ht l₁
  have w₂ := hf n ht (hg (k+1)) l₂
  have u₁ := abs_lt.mp u₁
  have u₂ := abs_lt.mp u₂
  rw [abs_le]
  constructor <;> linarith [v₁.1,v₁.2,v₂.1,v₂.2,u₁.1,u₁.2,u₂.1,u₂.2]

end NonparametricBayes.MonotoneUniform
