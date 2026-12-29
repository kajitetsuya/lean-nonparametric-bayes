/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.KLLayers
public import NonparametricBayes.Contraction.GoodEvidence

/-! # Different rejection and integrated miss exponents on distance bands
GV (2017), Theorems 8.19 and 8.23, pp. 207–209. The prior growth
need not be less than the exponent of an unweighted test. The usable
quantity is the alternative error multiplied by the prior mass.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- For every `j ≥ J`, the band of `S` at radius `j * r` splits into at most `exp v` cells that a
common test separates from `P`. The type II error times the prior mass of the band is small
relative to the prior mass of `W`. -/
def BandCosts (P : Measure X) (K : Θ → Measure X) (π : Measure Θ) (W S : Set Θ)
    (d : Θ → ℝ) (r v c : ℝ) (J : ℕ) : Prop :=
  ∀ j : ℕ, J ≤ j → ∃ (N : ℕ) (β : ℝ≥0∞), (N : ℝ) ≤ Real.exp v ∧
    Testable P K (band S d (j*r)) (N * layerDecay (6*c*v*j^2)) β ∧
    β * π (band S d (j*r)) ≤ π W * layerDecay (3*c*v*j^2)

theorem band_miss_decay_le {t : ℝ} (ht : 0 < t) (k : ℕ) :
    layerDecay (3*t*((k:ℝ)+1)^2) ≤ layerDecay (t+t) * layerDecay t ^ (k+1) := by
  rw [layerDecay_pow,layerDecay,layerDecay,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  push_cast
  linarith [mul_nonneg ht.le (sq_nonneg (k:ℝ)),mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) k)]

theorem BandCosts.exists_layers {P : Measure X} {K : Θ → Measure X} {π : Measure Θ}
    {W S : Set Θ} {d : Θ → ℝ} {r v c : ℝ} {J m : ℕ}
    (h : BandCosts P K π W S d r v c J) (hr : 0 < r) (hm : J ≤ m)
    (ht : 0 < layerScale c v m) (hv : v ≤ layerScale c v m) (k : ℕ) :
    let t := layerScale c v m
    let U := shell S d (m*r) k
    ∃ α β : ℝ≥0∞, Testable P K U α β ∧ α ≤ layerDecay t ^ (k+1) ∧
      β * π U ≤ layerDecay (t+t) * π W * (1 * layerDecay t ^ (k+1)) := by
  intro t U
  have hj : J ≤ (k+1)*m := hm.trans (by rw [Nat.add_mul,one_mul]; omega)
  obtain ⟨N,β,hN,⟨φ,hφ,hb,hs,he⟩,hmiss⟩ := h _ hj
  have hh := shell_subset_band (S := S) (d := d) hr m k
  refine ⟨_,β,⟨φ,hφ,hb,hs,fun θ hθ => he θ (hh hθ)⟩,?_,?_⟩
  · have heq : -(6*c*v*((((k+1)*m : ℕ) : ℝ)^2)) = -6*t*((k:ℝ)+1)^2 := by
      unfold t layerScale
      push_cast
      ring
    rw [layerDecay,heq]
    exact layer_size_le ht (hN.trans (Real.exp_le_exp.mpr hv))
  refine ((mul_le_mul' le_rfl (measure_mono hh)).trans hmiss).trans ?_
  rw [show 3*c*v*((((k+1)*m : ℕ) : ℝ)^2) = 3*t*((k:ℝ)+1)^2 by
    unfold t layerScale;push_cast;ring,one_mul,mul_comm _ (π W),mul_assoc (π W)]
  exact mul_le_mul' le_rfl (band_miss_decay_le ht k)

end NonparametricBayes
