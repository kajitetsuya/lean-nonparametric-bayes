/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Fractional.TiltedTesting
public import NonparametricBayes.Contraction.BandCosts

/-! # Covering bands by cells with a power separation
GV (2017), (8.46), (8.48), and (8.49), p. 220. The cells cover
an open band. Start with the second shell so that the upper edge of
each shell lies strictly below twice its inner radius.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {X Θ : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {q : Θ → X → ℝ} {S : Set Θ} {d : Θ → ℝ}

def HasPowerCells (P : Measure X) (q : Θ → X → ℝ) (A : Set Θ) (H s : ℝ) : Prop :=
  ∃ (N : ℕ) (U : Fin N → Set Θ), (N:ℝ) ≤ Real.exp H ∧
    (∀ θ ∈ A, ∃ i, θ ∈ U i) ∧
    ∀ i, ∀ b > Real.exp (-(s^2/2)), PowerSeparated P q (A ∩ U i) b

theorem HasPowerCells.testable_sampleLaw {A : Set Θ} {H s : ℝ} (h : HasPowerCells P q A H s)
    (hm : ∀ θ, Measurable (q θ)) (hi : ∀ θ, Integrable (q θ) P)
    (hn : ∀ θ x, 0 ≤ q θ x) (n : ℕ) :
    Testable (sampleLaw P n) (tiltedSample P q n) A
      (ENNReal.ofReal (Real.exp H) * layerDecay (n*s^2/2)) (layerDecay (n*s^2/2)) := by
  obtain ⟨N,U,hN,hU,hc⟩ := h
  have he : (Real.exp (-(s^2/2)))^n = Real.exp (-(n*s^2/2)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have ht (i) := testable_sampleLaw_of_limit (hc i) (fun θ _ => hm θ) (fun θ _ => hi θ)
    (fun θ _ => hn θ) (Real.exp_pos _).le n
  simp only [he] at ht
  obtain ⟨φ,hφ,hb,hu,ha⟩ := testable_of_cover U hU (fun _ => layerDecay (n*s^2/2)) ht
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact ⟨φ,hφ,hb,hu.trans (mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal hN) le_rfl),ha⟩

def openBand (S : Set Θ) (d : Θ → ℝ) (s : ℝ) := {θ ∈ S | s < d θ ∧ d θ < 2*s}

theorem shifted_shell_subset {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    shell S d (m*r) (k+1) ⊆ openBand S d ((((k+2)*m:ℕ):ℝ)*r) := by
  intro θ h
  refine ⟨h.1,?_,h.2.2.trans_lt ?_⟩
  · have hl := h.2.1
    push_cast at hl ⊢
    linarith
  · push_cast
    linarith [show 0 < (m:ℝ)*r by positivity,show 0 ≤ (k:ℝ)*m*r by positivity]

theorem shifted_shell_cover_le {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m) :
    {θ ∈ S | 2*((m:ℝ)*r) < d θ} ⊆ ⋃ k : ℕ, shell S d (m*r) (k+1) := by
  intro θ hθ
  obtain ⟨k,hk,hu⟩ := shell_exists (S := S) (d := d)
    (show 0 < (m:ℝ)*r by positivity) hθ.1 (j := 2) (by norm_num) (by simpa using hθ.2)
  exact mem_iUnion.mpr ⟨k-1,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩

theorem shifted_decay_le {v t : ℝ} (ht : 0 < t) (hv : v ≤ t) (k : ℕ) :
    ENNReal.ofReal (Real.exp v) * layerDecay (12*t*((k:ℝ)+2)^2) ≤
      layerDecay t ^ (k+1) := by
  rw [layerDecay_pow,layerDecay,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  push_cast
  linarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg ht.le (sq_nonneg (k:ℝ))]

end NonparametricBayes
