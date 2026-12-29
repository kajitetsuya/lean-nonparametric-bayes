/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.UniformRemainder
public import NonparametricBayes.Coverage.SpectralPrior

/-! # Paired marginal likelihood and derivative
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.5)–(2.6), p. 6 and (A.1), p. 35. Keep the cancellation inside the summand, including at zero smoothness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries WhiteNoise
open scoped Topology

def amplitude (k : Seq) (n : ℝ) (i : ℕ) := n*k i^2/freq i
def odds (k : Seq) (n a : ℝ) (i : ℕ) := amplitude k n i*damp a i
def shrink (u : ℝ) := u/(1+u)
def width (u : ℝ) := shrink u*(1-shrink u)

def criterion (k : Seq) (n : ℝ) (y : Seq) (a : ℝ) (i : ℕ) :=
  (shrink (odds k n a i)*(n*y i^2) - log (1+odds k n a i))/2

def slope (k : Seq) (n : ℝ) (y : Seq) (a : ℝ) (i : ℕ) :=
  log (freq i)*(shrink (odds k n a i) - width (odds k n a i)*(n*y i^2))

def objectiveValue (k : Seq) (n : ℝ) (y : Seq) (a : ℝ) :=
  ordered (criterion k n y a)

def score (k : Seq) (n : ℝ) (y : Seq) (a : ℝ) := ordered (slope k n y a)

theorem odds_eq (k : Seq) (n a : ℝ) (i : ℕ) :
    odds k n a i = n*k i^2/(freq i)^(1+2*a) := by
  have hi := zero_lt_one.trans_le (freq_ge i)
  rw [odds,amplitude,damp,show (i:ℝ)+1 = freq i from rfl,neg_mul,rpow_neg hi.le,rpow_add hi,rpow_one,
    ← div_eq_mul_inv,div_div]

theorem odds_pos {k : Seq} (hk : ∀ i, k i ≠ 0) {n : ℝ} (hn : 0 < n) (a : ℝ) (i : ℕ) :
    0 < odds k n a i := by
  rw [odds_eq]
  have h := zero_lt_one.trans_le (freq_ge i)
  have hu := hk i
  positivity

theorem odds_eq_precision {k : Seq} (hk : ∀ i, k i ≠ 0) (n a : ℝ) (i : ℕ) :
    odds k n a i = n/precision k a i := by
  rw [odds_eq,precision]
  have hx := hk i
  have ht := zero_lt_one.trans_le (freq_ge i)
  field_simp

theorem shrink_eq {k : Seq} (hk : ∀ i, k i ≠ 0) {n : ℝ} (hn : 0 < n) (a : ℝ) (i : ℕ) :
    shrink (odds k n a i) = multiplier k n a i := by
  rw [shrink,odds_eq_precision hk,multiplier_eq hk hn]
  have hp := precision_pos hk a i
  field_simp
  ring

theorem criterion_eq {k : Seq} (hk : ∀ i, k i ≠ 0) {n : ℝ} (hn : 0 < n)
    (y : Seq) (a : ℝ) (i : ℕ) :
    criterion k n y a i = -(log (1+n/precision k a i) -
      n^2/(n+precision k a i)*y i^2)/2 := by
  rw [criterion,shrink_eq hk hn,multiplier_eq hk hn,odds_eq_precision hk]
  ring

end NonparametricBayes.AdaptiveCredibleBall
