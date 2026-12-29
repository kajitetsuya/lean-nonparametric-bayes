/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.FiniteSeries
public import NonparametricBayes.Series.PolynomialEntropy

/-! # Statistical transfer at the finite-series resolution
GV (2017), (8.17), p. 206 and (10.32)–(10.33), p. 291.
Each sieve cell has diameter strictly smaller than the radius of
the local tests. The KL condition concerns just the product
of the two neighborhoods used for the witness.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {Θ X V : Type*} [MeasurableSpace X] {n q : ℕ}

def SeriesLocalTests (P : Measure X) (K : Θ → Measure X) (S : Set Θ)
    (d : Θ → ℝ) (e : Θ → Θ → ℝ) (n : ℕ) (r ξ κ : ℝ) :=
  ∀ v ≥ r, ∀ x ∈ S, v < d x →
    Testable P K {y | y ∈ S ∧ e x y < ξ*v}
      (layerDecay (κ*n*v^2)) (layerDecay (κ*n*v^2))

theorem SeriesLocalTests.sieveTests_two_mul_div {P : Measure X} {K : Θ → Measure X} {S : Set Θ}
    {d : Θ → ℝ} {e : Θ → Θ → ℝ} {r ξ κ C F : ℝ}
    (h : SeriesLocalTests P K S d e n r ξ κ)
    (hr : 0 < r) (hξ : 0 < ξ) (hF : 0 < F)
    (hn : 0 < n) (hc : 2*C < ξ*n) :
    SieveTests P K S d e (2*C*r/n) r (F*(n*r^2)) (κ/(6*F)) := by
  intro j hj x hx hd
  have he := le_mul_of_one_le_left hr.le (show 1 ≤ (j:ℝ) by exact_mod_cast hj)
  obtain ⟨φ,hm,hb,ha,hβ⟩ := h _ he x hx hd
  have ht : 6*(κ/(6*F))*(F*(n*r^2))*j^2 = κ*n*(j*r)^2 := by
    field_simp
  rw [ht]
  refine ⟨φ,hm,hb,ha,fun y hy => hβ y ⟨hy.1,hy.2.trans_lt ?_⟩⟩
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left he hξ.le)
  rw [div_lt_iff₀ (by positivity)]
  linarith [mul_lt_mul_of_pos_right hc hr]

theorem kl_le_ofReal_sq [MeasurableSpace Θ] {P : Measure X} {K : Kernel Θ X}
    {f : V → (Fin q → ℝ) → Θ} {d : V → V → ℝ} {v : V} {z : Fin q → ℝ}
    {ε C D : ℝ} (hc : 0 ≤ C) (hD : 5*C ≤ D) (he : 0 < ε)
    (hn : ∀ w, 0 ≤ d v w)
    (h : ∀ w, d v w ≤ 2*ε → ∀ y, euclideanGap y z < ε →
      kl P (K (f w y)) ≤ ENNReal.ofReal (C*n*((d v w)^2+(euclideanGap y z)^2))) :
    ∀ w, d v w ≤ 2*ε → ∀ y ∈ {y | euclideanGap y z < ε},
      kl P (K (f w y)) ≤ ENNReal.ofReal (D*(n*ε^2)) := by
  intro w hw y hy
  have ht : euclideanGap y z < ε := hy
  refine (h w hw y ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (hn w) hw 2)
      (pow_le_pow_left₀ (show 0 ≤ euclideanGap y z from Real.sqrt_nonneg _) ht.le 2))
    (show 0 ≤ C*n by positivity)
  linarith [mul_le_mul_of_nonneg_right hD (show 0 ≤ (n:ℝ)*ε^2 by positivity)]

end NonparametricBayes
