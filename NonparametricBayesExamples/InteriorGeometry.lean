/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.AtomicGeometry
public import NonparametricBayes.Testing.IID
public import NonparametricBayesExamples.Bernoulli

/-! # Bernoulli geometry on the entire parameter interval

The basic rate theorem of GV (2017), pp. 197–198, requires a global entropy bound
and only a local thickness bound. No trimming of the prior at zero or one is needed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes.Examples
open Hellinger

theorem coin_true {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    coin p {true} = ENNReal.ofReal p := by
  have hle : ENNReal.ofReal p ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hp.2
  simp [coin, min_eq_right hle]

theorem coin_false {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    coin p {false} = ENNReal.ofReal (1-p) := by
  have hle : ENNReal.ofReal p ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hp.2
  simp [coin, min_eq_right hle, ENNReal.ofReal_sub _ hp.1]

theorem coin_sq {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    (hellingerSq (coin p) (coin q)).toReal =
      (Real.sqrt p - Real.sqrt q)^2 + (Real.sqrt (1-p) - Real.sqrt (1-q))^2 := by
  rw [hellingerSq_finite, Fintype.sum_bool, coin_true hp, coin_true hq, coin_false hp,
    coin_false hq, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal hq.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2),
    ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem sq_sqrt_sub_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ |a-b| := by
  have ha' := Real.sq_sqrt ha
  have hb' := Real.sq_sqrt hb
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg a)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)]

theorem coin_sq_le {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    (hellingerSq (coin p) (coin q)).toReal ≤ 2 * |p-q| := by
  rw [coin_sq hp hq, two_mul]
  have he : |1-p-(1-q)| = |p-q| := by rw [show 1-p-(1-q) = -(p-q) by ring, abs_neg]
  exact add_le_add (sq_sqrt_sub_le_abs hp.1 hq.1)
    ((sq_sqrt_sub_le_abs (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)).trans he.le)

theorem coin_sq_lower {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    |p-q|^2 ≤ 4 * (hellingerSq (coin p) (coin q)).toReal := by
  have hu : Real.sqrt p + Real.sqrt q ≤ 2 := by
    have hp' := Real.sqrt_le_sqrt hp.2
    have hq' := Real.sqrt_le_sqrt hq.2
    rw [Real.sqrt_one] at hp' hq'
    linarith
  have hm : (Real.sqrt p + Real.sqrt q)^2 ≤ 4 := by
    nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg q]
  have he : p-q = (Real.sqrt p+Real.sqrt q)*(Real.sqrt p-Real.sqrt q) := by
    rw [← sq_sub_sq, Real.sq_sqrt hp.1, Real.sq_sqrt hq.1]
  rw [coin_sq hp hq, sq_abs, he, mul_pow]
  exact mul_le_mul hm (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (by norm_num)

/-- A grid with n+1 cells covers the full interval in squared Hellinger
diameter 2/n. The last cell covers the endpoint 1. -/
theorem coin_cells {n : ℕ} (hn : 0 < (n:ℝ)) {s : ℝ} (hs : 2 ≤ n*s)
    (hc : (n:ℝ)+1 ≤ Real.exp (n*s)) :
    HasCells (Icc (0:ℝ) 1) (fun p q => (hellingerSq (coin p) (coin q)).toReal)
      s (n*s) := by
  let U := fun j : Fin (n+1) => {p : ℝ | ⌊(n:ℝ)*p⌋₊ = j.val}
  refine ⟨n+1, U, by simpa using hc, ?_, ?_⟩
  · intro p hp
    have h : ⌊(n:ℝ)*p⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith [hp.2])
    exact ⟨⟨_,Nat.lt_succ_of_le h⟩, rfl⟩
  intro j p hp q hq
  have hcell (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1 ∩ U j) :
      (j.val:ℝ) ≤ n*x ∧ n*x < j.val+1 := by
    have he : ⌊(n:ℝ)*x⌋₊ = j.val := hx.2
    rw [← he]
    exact ⟨Nat.floor_le (mul_nonneg hn.le hx.1.1), Nat.lt_floor_add_one _⟩
  obtain ⟨hp₁,hp₂⟩ := hcell p hp
  obtain ⟨hq₁,hq₂⟩ := hcell q hq
  apply (coin_sq_le hp.1 hq.1).trans
  apply (mul_le_mul_iff_right₀ hn).mp
  rcases le_total p q with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

end NonparametricBayes.Examples
