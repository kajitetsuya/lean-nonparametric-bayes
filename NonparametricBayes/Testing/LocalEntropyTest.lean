/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Testing.ShellRisk

/-! # Local testing under strict entropy conditions
GV (2017), Theorem D.5, pp. 538–539. Use a closed outer loss cutoff
and halve the external covering radius. This explicit correction ensures
that the new center is testable and avoids boundary omissions.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace NonparametricBayes

theorem shell_decay_pow_eq (K ε : ℝ) (j : ℕ) :
    ENNReal.ofReal (Real.exp (-K * ε^2)) ^ (j^2) =
      ENNReal.ofReal (Real.exp (-K * (j*ε)^2)) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- A single test, valid at every integer multiple of the starting
radius. The multiplier of either error may be chosen separately. An
external cover is needed only at the discrete sequence of radii. -/
theorem local_entropy_test {Θ X Y : Type*} [MeasurableSpace X]
    {P : Measure X} {Q : Θ → Measure X} {S : Set Θ}
    (d : Θ → ℝ) (e : Θ → Θ → ℝ) (t : Y → Θ → ℝ)
    {K ε ξ : ℝ} (hK : 0 < K) (he : 0 < ε) {N : ℕ} {a b : ℝ≥0∞}
    (ht : ∀ y, ∀ x ∈ S, ∀ z ∈ S, e x z ≤ t y x + t y z)
    (hc : ∀ j : ℕ, 1 ≤ j → ∃ C : Finset Y, C.card ≤ N ∧
      StrictNet {z | z ∈ S ∧ d z ≤ 2*(j*ε)} t (ξ*(j*ε)/2) C)
    (hl : ∀ j : ℕ, 1 ≤ j → ∀ x ∈ S, j*ε < d x →
      Testable P Q {z | z ∈ S ∧ e x z < ξ*(j*ε)}
        (a * ENNReal.ofReal (Real.exp (-K * (j*ε)^2)))
        (b * ENNReal.ofReal (Real.exp (-K * (j*ε)^2)))) :
    let ρ := ENNReal.ofReal (Real.exp (-K * ε^2))
    ∃ φ : X → ℝ≥0∞, Measurable φ ∧ (∀ x, φ x ≤ 1) ∧
      (∫⁻ x, φ x ∂P) ≤ (N * a) * (ρ * (1-ρ)⁻¹) ∧
      ∀ j : ℕ, 1 ≤ j → ∀ θ ∈ S, j*ε < d θ →
        (∫⁻ x, 1 - φ x ∂Q θ) ≤ b * ENNReal.ofReal (Real.exp (-K * (j*ε)^2)) := by
  let ρ := ENNReal.ofReal (Real.exp (-K * ε^2))
  let r := fun k : ℕ => ξ * (((k+1 : ℕ) : ℝ) * ε)
  have hr : ρ ≤ 1 := ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK.le) (sq_nonneg ε)))
  have hn (k : ℕ) : ∃ C : Finset Y, C.card ≤ N ∧ StrictNet (shell S d ε k) t (r k/2) C := by
    obtain ⟨C,hN,hc'⟩ := hc (k+1) (Nat.succ_pos k)
    refine ⟨C,hN, fun z hz => hc' z ⟨hz.1,hz.2.2.trans ?_⟩⟩
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he.le]
  have hh (k : ℕ) : ∀ x ∈ shell S d ε k, Testable P Q
      {z | z ∈ shell S d ε k ∧ e x z < r k}
      (a * ρ^((k+1)^2)) (b * ρ^((k+1)^2)) := by
    intro x hx
    obtain ⟨φ,hm,hb,ha,hβ⟩ := hl (k+1) (Nat.succ_pos k) x hx.1 (by simpa using hx.2.1)
    rw [show ρ^((k+1)^2) = _ from shell_decay_pow_eq K ε (k+1)]
    exact ⟨φ,hm,hb,ha,fun z hz => hβ z ⟨hz.1.1,hz.2⟩⟩
  obtain ⟨φ,hm,hb,ha,hβ⟩ := exists_shell_test_of_external he hr r t ht hn hh
  exact ⟨φ,hm,hb,ha,fun j hj θ hs hd => (hβ j hj θ hs hd).trans_eq
    (congrArg (b * ·) (shell_decay_pow_eq K ε j))⟩

variable {Θ : Type*} {S : Set Θ} {d : Θ → Θ → ℝ} {r : ℝ}

/-- Convert a finite packing bound directly to the existing entropy
interface used in the iid contraction theorem. -/
theorem hasCells_of_packing {N : ℕ} {H : ℝ}
    (hd : ∀ x ∈ S, d x x < r) (hs : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x)
    (ht : ∀ y ∈ S, ∀ x ∈ S, ∀ z ∈ S, d x z ≤ d y x + d y z)
    (hb : ∀ F, IsPacking S d r F → F.card ≤ N)
    (hN : (N : ℝ) ≤ Real.exp H) : HasCells S d (r+r) H := by
  obtain ⟨F,hf,hc,hn,_⟩ := exists_packing_net hd hs hb
  exact hc.hasCells ((Nat.cast_le.mpr hn).trans hN) (fun y hy => ht y (hf.1 hy))

end NonparametricBayes
