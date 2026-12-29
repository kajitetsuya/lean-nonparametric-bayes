/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.GrowthBand
public import NonparametricBayes.Contraction.KLContraction
public import NonparametricBayes.Contraction.NullPrior

/-! # Dimension-dependent contraction with a local approximation
GV (2017), Theorem 9.1, pp. 234–235. Parameter spaces, models,
and truths can change with the row. The witness uses KL alone.
A change in parameter units affects only the local width w.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger
variable {E X : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [MeasurableSpace X]

/-- The hypotheses of the series contraction theorem around one center: prior growth, divergence
near the center, and a local comparison of the parameter distance with the Hellinger distance. -/
def LocalGeometry (P : Measure X) (q : E → Measure X) (π : Measure E) (S : Set E)
    (loss : E → ℝ) (r v t : ℝ) : Prop :=
  ∃ (z : E) (w L C : ℝ) (d : ℕ), z ∈ S ∧ 0 < w ∧ 0 ≤ L ∧ 0 ≤ C ∧
    BallGrowth π S C d ∧ C*(1+8*L)^d ≤ Real.exp v ∧ (d:ℝ) ≤ v ∧
    (∀ θ ∈ S ∩ ball z w, FiniteKL P (q θ) ∧ (kl P (q θ)).toReal ≤ t) ∧
    (∀ θ ∈ S, (loss θ)^2 ≤ (hellingerSq P (q θ)).toReal) ∧
    ∀ j : ℕ, 1 ≤ j →
      (∀ θ ∈ band S loss (j*r), dist θ z ≤ L*(j*w)) ∧
      ∀ θ ∈ band S loss (j*r), ∀ η ∈ band S loss (j*r), dist θ η < j*w →
        (hellingerSq (q θ) (q η)).toReal ≤ (j*r)^2/12

variable [OpensMeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
    {P M : Measure X} [IsProbabilityMeasure P] [SigmaFinite M]
    {q : E → Measure X} [∀ θ, IsProbabilityMeasure (q θ)]
    {loss : E → ℝ} {S : Set E} {r v t : ℝ}

theorem LocalGeometry.exists_iid_geometry {n : ℕ} {K : E → Measure (Fin n → X)}
    (h : LocalGeometry P q π S loss r v t)
    (hs : MeasurableSet S) (hπ : π Sᶜ = 0) (hr : 0 < r) (ht : n*t ≤ v)
    (hK : ∀ θ ∈ S, K θ = sampleLaw (q θ) n)
    (hp : P ≪ M) (hq : ∀ θ ∈ S, q θ ≪ M) :
    ∃ W : Set E, MeasurableSet W ∧ 0 < π W ∧
      (∀ θ ∈ W, FiniteKL (sampleLaw P n) (K θ) ∧ (kl (sampleLaw P n) (K θ)).toReal ≤ v) ∧
      (∀ j : ℕ, 1 ≤ j → HasTestCover (sampleLaw P n) K (band S loss (j*r))
        v (n*(j*r)^2/12)) ∧
      ∀ j : ℕ, 1 ≤ j → π (band S loss (j*r)) ≤ π W * ENNReal.ofReal (Real.exp (2*v*j)) := by
  obtain ⟨z,w,L,C,d,hz,hw,hl,hc,hg,hv,hd,hi,he,hb⟩ := h
  have hu : π ≠ 0 := by intro h;have hh := measure_univ (μ := π);simp [h] at hh
  have hmin := hg.positive hu hz hw
  have heq : π (S ∩ ball z w) = π (ball z w) := by
    apply measure_congr
    filter_upwards [show ∀ᵐ x ∂π, x ∈ S from hπ] with x hx
    simp [hx]
  refine ⟨_,hs.inter measurableSet_ball,hmin.trans_eq heq.symm,?_,?_,?_⟩
  · intro θ hθ
    obtain ⟨hf,hkl⟩ := hi θ hθ
    rw [hK θ hθ.1]
    refine ⟨finiteKL_pi (fun _ => hf),?_⟩
    unfold sampleLaw
    rw [kl_eq_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_natCast]
    exact (mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg n)).trans ht
  · intro j hj
    obtain ⟨h1,h2⟩ := hb j hj
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    have hjr := mul_pos hj' hr
    refine hasTestCover_iid_band q (fun θ hθ => hK θ (by exact hθ.1)) hp
        (fun θ hθ => hq θ (by exact hθ.1))
      (s := (j*r)^2/12) (by positivity) (by linarith)
      (hg.hasCells_cells hu hz hc hl (mul_pos hj' hw) hv (fun _ hθ => by exact hθ.1) h1 h2) ?_
    intro θ hθ
    rw [show 12*(((j:ℝ)*r)^2 / 12) = ((j:ℝ)*r)^2 by ring]
    exact (pow_le_pow_left₀ hjr.le hθ.2.1.le 2).trans (he θ hθ.1)
  intro j hj
  rw [heq]
  exact hg.shell_mass_le hz hc hl hw hv hd (by exact_mod_cast hj) (hb j hj).1

end NonparametricBayes
