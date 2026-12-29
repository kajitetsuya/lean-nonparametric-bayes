/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.UniformAbel
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Summable perturbations of ordered series
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.5)–(2.6), p. 6. A uniformly summable error preserves convergence with the natural ordering.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise
open scoped Topology

variable {X : Type*} {S : Set X} {x b : ℕ → ℝ} {f g : X → ℕ → ℝ}

theorem tendstoUniformlyOn_ordered_uniform
    (h : UniformCauchySeqOn (fun n a => prefixSum (f a) n) atTop S) :
    TendstoUniformlyOn (fun n a => prefixSum (f a) n) (fun a => ordered (f a)) atTop S :=
  h.tendstoUniformlyOn_of_tendsto fun _ ha => (h.cauchySeq ha).tendsto_limUnder

theorem tendstoUniformlyOn_perturb_abel {u : ℝ} (hx : sumsTo x u)
    (hf : ∀ a ∈ S, Antitone (f a)) (hp : ∀ a ∈ S, ∀ i, f a i ∈ Icc (0:ℝ) 1)
    (hb : Summable b) (he : ∀ a ∈ S, ∀ i, |g a i - f a i*x i| ≤ b i) :
    TendstoUniformlyOn (fun n a => prefixSum (g a) n) (fun a => ordered (g a)) atTop S := by
  let R := fun i a => g a i - f a i*x i
  have hh := tendstoUniformlyOn_tsum_nat (s := S) (f := R) hb
    (fun i a ha => by rw [Real.norm_eq_abs];exact he a ha i)
  have ht :=
      (tendstoUniformlyOn_ordered_uniform (f := fun a i => f a i*x i)
        (uniformCauchySeqOn_prefixSum hx hf hp)).add hh
  apply tendstoUniformlyOn_ordered_uniform
  have h₁ : (fun n a => prefixSum (fun i => f a i*x i) n + ∑ i ∈ Finset.range n, R i a) =
      (fun n a => prefixSum (g a) n) := by
    funext n a
    unfold prefixSum R
    rw [← Finset.sum_add_distrib]
    simp
  rw [← h₁]
  exact ht.uniformCauchySeqOn

def damp (a : ℝ) (i : ℕ) := ((i:ℝ)+1)^(-2*a)

theorem damp_anti {a : ℝ} (ha : 0 ≤ a) : Antitone (damp a) := by
  intro i j hij
  exact rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)

theorem damp_mem_Icc_zero {a : ℝ} (ha : 0 ≤ a) (i : ℕ) : damp a i ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold damp;positivity,rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)⟩

theorem tendstoUniformlyOn_power_series {u : ℝ} (hx : sumsTo x u) (hb : Summable b)
    {F : ℝ → ℕ → ℝ} (he : ∀ a : ℝ, 0 ≤ a → ∀ i, |F a i-damp a i*x i| ≤ b i) :
    TendstoUniformlyOn (fun n a => prefixSum (F a) n) (fun a => ordered (F a)) atTop (Ici 0) :=
  tendstoUniformlyOn_perturb_abel (f := damp) hx (fun _ ha => damp_anti ha)
      (fun _ ha => damp_mem_Icc_zero ha) hb he

end NonparametricBayes.AdaptiveCredibleBall
