/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.LayerPropagation

/-! # Comparing network layers through different smooth approximants
Finocchio and Schmidt-Hieber, arXiv:2105.07410v3, Lemma 17 and the proof of Theorem 2. Only the approximant
at the actual structure propagates discrepancies. The net point
need not obey the same Hölder exponent.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.DeepGaussianProcess

variable {α β u v E : ℝ}

theorem local_power_le (ha : α ∈ Ioc (0:ℝ) 1) (hb : β ≤ α)
    (hu : 0 ≤ u) (hv : v ∈ Icc (0:ℝ) 1)
    (he : u^α ≤ E) (hf : v^β ≤ E) :
    (2*u+5*v)^α ≤ 7*E := by
  have h := Real.rpow_add_le_add_rpow (show 0 ≤ 2*u by positivity)
    (show 0 ≤ 5*v by have := hv.1;positivity) ha.1.le ha.2
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hu,mul_rpow (by norm_num : (0:ℝ) ≤ 5) hv.1] at h
  have h₂ : (2:ℝ)^α ≤ 2 := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha.2
  have h₅ : (5:ℝ)^α ≤ 5 := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5) ha.2
  have h₀ : v^α ≤ E := by
    rcases hv.1.eq_or_lt with h0|h0
    · rw [← h0,zero_rpow ha.1.ne']
      exact (rpow_nonneg hu _).trans he
    exact (rpow_le_rpow_of_exponent_ge h0 hv.2 hb).trans hf
  linarith [mul_le_mul h₂ he (rpow_nonneg hu α) (by norm_num),
    mul_le_mul h₅ h₀ (rpow_nonneg hv.1 α) (by norm_num)]

theorem propagate_one_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {x y : X} {f g h : X → Y} {K d : ℝ} (hk : 0 ≤ K) (hb : 0 ≤ β)
    (hd : dist x y ≤ d) (hf : dist (f x) (h x) ≤ 2*u)
    (hg : dist (h y) (g y) ≤ 5*v)
    (hh : dist (h x) (h y) ≤ K*(dist x y)^β) :
    dist (f x) (g y) ≤ 2*u+5*v + K*d^β := by
  have hp := mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg hd hb) hk
  linarith [dist_triangle (f x) (h x) (g y),dist_triangle (h x) (h y) (g y)]

theorem downstream_mono {a b : ℕ → ℝ} {i n : ℕ}
    (ha : ∀ j < n, a j ∈ Ioc (0:ℝ) 1)
    (hb : ∀ j < n, b j ∈ Ioc (0:ℝ) 1)
    (hle : ∀ j < n, b j ≤ a j) :
    downstream a i n ∈ Ioc (0:ℝ) 1 ∧ downstream b i n ≤ downstream a i n := by
  unfold downstream
  refine ⟨⟨Finset.prod_pos (fun j hj => (ha j (Finset.mem_Ico.mp hj).2).1),?_⟩,
    Finset.prod_le_prod₀ (fun j hj => (hb j (Finset.mem_Ico.mp hj).2).1.le)
      (fun j hj => hle j (Finset.mem_Ico.mp hj).2)⟩
  exact Finset.prod_le_one₀ (fun j hj => (ha j (Finset.mem_Ico.mp hj).2).1.le)
    (fun j hj => (ha j (Finset.mem_Ico.mp hj).2).2)

end NonparametricBayes.DeepGaussianProcess
