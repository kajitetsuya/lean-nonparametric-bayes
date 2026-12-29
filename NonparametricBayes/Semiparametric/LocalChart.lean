/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.QuadraticDensity
public import NonparametricBayes.Semiparametric.ExpectedNormal

/-! # From an actual restricted marginal to expected total variation
GV (2017), Theorems 12.8–9, pp. 371–376. One comparison suffices for any functional represented by the marginal kernel.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

variable {S : Measure ℝ} {θ s I G c L t : ℝ}

def Chart (S : Measure ℝ) (θ s I G c L t : ℝ) : Prop :=
  0 < s ∧ c ≤ I ∧ |G| ≤ L ∧
    ∃ (A : Set ℝ) (p : ℝ → ℝ≥0∞) (K r : ℝ), MeasurableSet A ∧
      0 < K ∧ IsFiniteMeasure ((volume.restrict A).withDensity p) ∧
      (target θ s I G).real Aᶜ ≤ t ∧
      Captures S ((volume.restrict A).withDensity p) r t ∧ scoreBand θ s I G t t A p K

theorem Chart.certified (h : Chart S θ s I G c L t) (hc : 0 < c)
    (ht : 0 ≤ t) (he : 2*t ≤ c/8) (hk : t ≤ 1) :
    Certified S θ s I G c L t t t t := by
  obtain ⟨hs,hI,hG,A,p,K,r,hA,hK,hM,hl,hw,hb⟩ := h
  have hp := hc.trans_le hI
  have hf := mul_pos (factor_pos hs hp G) hK
  have hm := (target_moment hc hI hG hs θ).1
  have hu := integrable_exp_small (W := weight θ s) (by unfold weight;fun_prop)
    (weight_nonneg _ _) hm (by linarith : t ≤ c/8)
  have hd := integrable_exp_small (W := weight θ s) (by unfold weight;fun_prop)
    (weight_nonneg _ _) hm (by linarith : -t ≤ c/8)
  simp only [neg_mul] at hd
  have : IsFiniteMeasure (ENNReal.ofReal (factor s I G*K) • (volume.restrict A).withDensity p) :=
    ⟨by rw [smul_apply,smul_eq_mul];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  exact ⟨hs,hI,hG,A,ENNReal.ofReal (factor s I G*K) • (volume.restrict A).withDensity p,
    inferInstance,_,hl,hw.rescale hf,(hb.sandwich hs hp hA).localBounds hk hd hu hA⟩

variable {J : Type*} {l : Filter J} {X : J → Type*} [∀ j, MeasurableSpace (X j)]
    {θ₀ sₙ Iₙ : J → ℝ} {Z : ∀ j, X j → ℝ}

theorem tendsto_chart (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (S : ∀ j, Kernel (X j) ℝ) [∀ j, IsMarkovKernel (S j)] (hz : ∀ j, Measurable (Z j))
    (h : ∀ ε : ℝ, 0 < ε → ∃ c L : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ᶠ j in l,
      (μ j).real {x | ¬ Chart (S j x) (θ₀ j) (sₙ j) (Iₙ j) (Z j x) c L t} ≤ ε) :
    Tendsto (fun j => meanTV (μ j) (S j) (comparison (θ₀ j) (sₙ j) (Iₙ j) (hz j))) l (𝓝 0) := by
  refine tendsto_meanTV μ S _ ?_
  intro ε he
  obtain ⟨c,L,hc,hu⟩ := h ε he
  obtain ⟨t,ht,ht',hb⟩ := exists_cost hc L he
  let a := min t 1
  have ha : 0 < a := lt_min ht one_pos
  have ha' : a ≤ t := min_le_left _ _
  have h₀ : cost c L a a a a ≤ cost c L t t t t := by
    unfold cost
    have := budget_nonneg c L
    gcongr
  filter_upwards [hu a ha] with j hj
  refine ⟨{x | Chart (S j x) (θ₀ j) (sₙ j) (Iₙ j) (Z j x) c L a},hj,?_⟩
  intro x hx
  have hh : 2*a ≤ c/8 := by linarith
  have hs := Chart.certified hx hc ha.le hh (min_le_right _ _)
  exact (hs.tvDist_target_le_cost hc ha.le hh ha.le ha.le).trans (h₀.trans hb)

end NonparametricBayes.LocalAsymptoticNormality
