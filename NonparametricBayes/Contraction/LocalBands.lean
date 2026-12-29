/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.LayerContraction

/-! # From local entropy at integer multiples to summable layer errors
GV (2017), Theorem 8.11, pp. 200–202. Each thin shell lies in a band
whose outer radius is twice its inner radius. Only the bands need test
covers and upper prior-mass bounds.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes
variable {Θ X : Type*} [MeasurableSpace X]

/-- The points of `S` whose loss `d` lies in `(r, 2 * r]`. -/
def band (S : Set Θ) (d : Θ → ℝ) (r : ℝ) : Set Θ :=
  {x | x ∈ S ∧ r < d x ∧ d x ≤ 2*r}

theorem shell_subset_band {S : Set Θ} {d : Θ → ℝ} {r : ℝ} (hr : 0 < r) (m k : ℕ) :
    shell S d (m*r) k ⊆ band S d (((k+1)*m : ℕ)*r) := by
  intro x hx
  unfold band
  refine ⟨hx.1,?_,hx.2.2.trans ?_⟩
  · push_cast
    rw [mul_assoc]
    exact hx.2.1
  · push_cast
    have hu : (0 : ℝ) ≤ k * ((m:ℝ)*r) := by positivity
    linarith

theorem HasTestCover.subset_test {P : Measure X} {Q : Θ → Measure X}
    {A B : Set Θ} {H E : ℝ} (h : HasTestCover P Q B H E) (hs : A ⊆ B) :
    ∃ N : ℕ, (N : ℝ) ≤ Real.exp H ∧ Testable P Q A (N * ENNReal.ofReal (Real.exp (-E)))
      (ENNReal.ofReal (Real.exp (-E))) := by
  obtain ⟨N,U,hN,hc,ht⟩ := h
  refine ⟨N,hN,?_⟩
  have htest (i) : Testable P Q (A ∩ U i) (ENNReal.ofReal (Real.exp (-E)))
      (ENNReal.ofReal (Real.exp (-E))) := by
    obtain ⟨φ,hm,hb,ha,hβ⟩ := ht i
    exact ⟨φ,hm,hb,ha,fun θ hθ => hβ θ ⟨hs hθ.1,hθ.2⟩⟩
  simpa using testable_of_cover U (fun θ hθ => hc θ (hs hθ))
    (fun _ => ENNReal.ofReal (Real.exp (-E))) htest

/-- Budget for a multiplier m at information level v. -/
def layerScale (c v : ℝ) (m : ℕ) := c * (m:ℝ)^2 * v

theorem layerTests_of_bands {P : Measure X} {Q : Θ → Measure X}
    {S : Set Θ} {d : Θ → ℝ} {J m : ℕ} {c v r : ℝ}
    (hr : 0 < r) (hm : J ≤ m) (hv : v ≤ layerScale c v m)
    (ht : ∀ j : ℕ, J ≤ j → HasTestCover P Q (band S d (j*r)) v (6 * c * v * j^2)) :
    LayerTests P Q (shell S d (m*r)) (layerScale c v m) := by
  intro k
  have hj : J ≤ (k+1)*m := hm.trans (by rw [Nat.add_mul,one_mul]; omega)
  obtain ⟨N,hN,h⟩ := (ht _ hj).subset_test (shell_subset_band hr m k)
  refine ⟨N,hN.trans (Real.exp_le_exp.mpr hv),?_⟩
  rw [show -6 * layerScale c v m * ((k:ℝ)+1)^2 = -(6*c*v*((((k+1)*m : ℕ) : ℝ)^2)) by
    unfold layerScale; push_cast; ring]
  exact h

theorem measure_shell_le_of_bands [MeasurableSpace Θ] {π : Measure Θ}
    {S W : Set Θ} {d : Θ → ℝ} {J m : ℕ} {c v r : ℝ}
    (hr : 0 < r) (hm : J ≤ m)
    (hp : ∀ j : ℕ, J ≤ j → π (band S d (j*r)) ≤
      π W * ENNReal.ofReal (Real.exp (3*c*v*j^2))) (k : ℕ) :
    π (shell S d (m*r) k) ≤
      π W * ENNReal.ofReal (Real.exp (3*layerScale c v m*((k:ℝ)+1)^2)) := by
  have hj : J ≤ (k+1)*m := hm.trans (by rw [Nat.add_mul,one_mul]; omega)
  refine (measure_mono (shell_subset_band hr m k)).trans ((hp _ hj).trans_eq ?_)
  unfold layerScale
  push_cast
  ring_nf

end NonparametricBayes
