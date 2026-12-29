/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Ordered series of independent centered random variables
GV (2017), Theorem 12.17, pp. 385–386. Almost-sure convergence concerns initial segments in the given order, which need not converge absolutely.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology

def prefixSum (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, x i

def sumsTo (x : ℕ → ℝ) (a : ℝ) := Tendsto (prefixSum x) atTop (𝓝 a)
def ordered (x : ℕ → ℝ) := limUnder atTop (prefixSum x)

theorem ordered_measurable : Measurable ordered := by
  have h (n : ℕ) : StronglyMeasurable (fun x => prefixSum x n) := by
    unfold prefixSum
    fun_prop
  exact (StronglyMeasurable.limUnder (l := atTop) h).measurable

theorem sumsTo.ordered_eq {x : ℕ → ℝ} {a : ℝ} (h : sumsTo x a) : ordered x = a :=
  Tendsto.limUnder_eq h

theorem sumsTo_tsum {x : ℕ → ℝ} (h : Summable x) : sumsTo x (∑' i, x i) :=
  h.hasSum.tendsto_sum_nat

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ}

def running (f : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) := ∑ i ∈ Finset.range (n+1), f i x

theorem running_martingale (hm : ∀ i, StronglyMeasurable (f i)) (hi : iIndepFun f μ)
    (h : ∀ i, Integrable (f i) μ) (hc : ∀ i, ∫ x, f i x ∂μ = 0) :
    Martingale (running f) (Filtration.natural f hm) μ := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro n
    refine Finset.stronglyMeasurable_fun_sum _ fun i h₀ => ?_
    have hh := Filtration.stronglyAdapted_natural (u := f) hm
    exact (hh i).mono ((Filtration.natural f hm).mono
      (Nat.le_of_lt_succ (Finset.mem_range.mp h₀)))
  · exact fun _ => integrable_finsetSum _ (fun i _ => h i)
  intro n
  have he : running f (n+1) - running f n = f (n+1) := by
    funext x
    simp [running,Finset.sum_range_succ]
  rw [he]
  simpa only [hc] using! hi.condExp_natural_ae_eq_of_lt hm (Nat.lt_succ_self n)

theorem ae_sumsTo_running {R : ℝ≥0} (hm : ∀ i, StronglyMeasurable (f i)) (hi : iIndepFun f μ)
    (h : ∀ i, Integrable (f i) μ) (hc : ∀ i, ∫ x, f i x ∂μ = 0)
    (hb : ∀ n, eLpNorm (running f n) 1 μ ≤ R) :
    ∀ᵐ x ∂μ, sumsTo (fun i => f i x) (ordered fun i => f i x) := by
  filter_upwards [(running_martingale hm hi h hc).submartingale.exists_ae_tendsto_of_bdd
      ((iSup_le hb).trans_lt ENNReal.coe_lt_top)]
    with x hx
  obtain ⟨a,ha⟩ := hx
  have ht : sumsTo (fun i => f i x) a := (tendsto_add_atTop_iff_nat 1).mp ha
  rw [ht.ordered_eq]
  exact ht

end NonparametricBayes.WhiteNoise
