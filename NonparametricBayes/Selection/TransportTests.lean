/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.ShellTests
public import NonparametricBayes.Contraction.BandExponent
public import NonparametricBayes.Testing.Entropy

/-! # Local entropy tests against transported likelihood envelopes
Rousseau and Szabó, MMLE paper, (2.7)–(2.9), PDF p. 7
and Theorem 2.1, PDF p. 9. The alternatives are measures,
not necessarily probabilities. Internal centers suffice at
the literal radius including both annular endpoints.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace X]

def TransportBands (P : Measure X) (Q : Θ → Measure X)
    (S : Set Θ) (d : Θ → ℝ) (e : Θ → Θ → ℝ) (ζ c r : ℝ) :=
  (∀ θ ∈ S, Testable P Q {y | e θ y ≤ ζ*d θ}
    (layerDecay (c*(d θ)^2)) (layerDecay (c*(d θ)^2))) ∧
  ∀ u ≥ r, ∃ F : Finset Θ, (F.card:ℝ) ≤ exp (c*u^2/2) ∧
    (∀ θ ∈ F, θ ∈ S ∧ u ≤ d θ ∧ d θ ≤ 2*u) ∧
    ∀ y ∈ S, u ≤ d y → d y ≤ 2*u → ∃ θ ∈ F, e θ y ≤ ζ*u

variable {P : Measure X} {Q : Θ → Measure X} {S : Set Θ} {d : Θ → ℝ}
    {e : Θ → Θ → ℝ} {ζ c r t : ℝ}

theorem transport_decay_mono {u v : ℝ} (h : u ≤ v) : layerDecay v ≤ layerDecay u :=
  ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg h))

theorem TransportBands.hasTestCover_shell (h : TransportBands P Q S d e ζ c r)
    (hr : 0 < r) (hc : 0 ≤ c) (hz : 0 ≤ ζ) (k : ℕ) :
    let u := ((k:ℝ)+1)*r
    HasTestCover P Q (shell S d r k) (c*u^2/2) (c*u^2) := by
  classical
  intro u
  have hu : r ≤ u := by unfold u;nlinarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨F,hF,hi,hn⟩ := h.2 u hu
  let f := (Fintype.equivFin (↥F)).symm
  refine ⟨_,fun j => {y | e (f j) y ≤ ζ*u},by simpa using hF,?_,?_⟩
  · intro y hy
    have hh : d y ≤ 2*u := by
      unfold u
      nlinarith [hy.2.2,Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨θ,hθ,he⟩ := hn y hy.1 hy.2.1.le hh
    exact ⟨f.symm ⟨θ,hθ⟩,by simpa using he⟩
  intro j
  obtain ⟨hs,hd,_⟩ := hi (f j) (f j).property
  obtain ⟨φ,hm,hb,hα,hβ⟩ := h.1 _ hs
  have hh := transport_decay_mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr.le.trans hu) hd 2) hc)
  exact ⟨φ,hm,hb,hα.trans hh,fun y hy => (hβ y
    (le_trans hy.2 (mul_le_mul_of_nonneg_left hd hz))).trans hh⟩

theorem TransportBands.testable_setOf_and_mem (h : TransportBands P Q S d e ζ c r)
    (hr : 0 < r) (hc : 0 ≤ c) (hz : 0 ≤ ζ)
    (ht : 1 ≤ t) (hd : 2*t ≤ c*r^2) :
    Testable P Q {y | y ∈ S ∧ r < d y} (2*layerDecay t) (layerDecay t) := by
  have hp : layerDecay t ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (by linarith))
  have hs (k : ℕ) : Testable P Q (shell S d r k)
      (1 * layerDecay t ^ ((k+1)^2)) (1 * layerDecay t ^ ((k+1)^2)) := by
    rw [one_mul,layerDecay_pow,neg_mul]
    have he := mul_le_mul_of_nonneg_right hd (sq_nonneg ((k:ℝ)+1))
    have hh := h.hasTestCover_shell hr hc hz k
    apply hh.testable
    · push_cast;linarith
    · push_cast;linarith [show 0 ≤ t*((k:ℝ)+1)^2 by
        exact mul_nonneg (zero_le_one.trans ht) (sq_nonneg _)]
  obtain ⟨φ,hm,hb,hα,hβ⟩ := exists_shell_test hr hp hs
  rw [one_mul] at hα
  refine ⟨φ,hm,hb,hα.trans (layerSeries_le ht),fun y hy => ?_⟩
  simpa using hβ 1 le_rfl y hy.1 (by simpa using hy.2)

end NonparametricBayes
