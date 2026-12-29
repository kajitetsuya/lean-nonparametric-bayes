/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.BandCosts
public import NonparametricBayes.Contraction.LocalKLIID

/-! # Local entropy with separate testing and loss functions
GV (2017), Theorem 8.19, p. 207. External centers require room
to recenter inside the band. No inequality relating the loss to
the covering discrepancy is assumed.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {P : Measure X} {K : Θ → Measure X} {π : Measure Θ}
    {W S : Set Θ} {d : Θ → ℝ} {r v c : ℝ} {J : ℕ}

theorem bandCosts_of_symmetric
    (ht : ∀ j : ℕ, J ≤ j → HasTestCover P K (band S d (j*r)) v (6*c*v*j^2))
    (hm : ∀ j : ℕ, J ≤ j → π (band S d (j*r)) ≤
      π W * ENNReal.ofReal (Real.exp (3*c*v*j^2))) :
    BandCosts P K π W S d r v c J := by
  intro j hj
  obtain ⟨N,hN,htest⟩ := (ht j hj).subset_test (Subset.refl _)
  refine ⟨N,_,hN,htest,?_⟩
  refine (mul_le_mul' le_rfl (hm j hj)).trans_eq ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    show -(6*c*v*(j:ℝ)^2)+3*c*v*j^2 = -(3*c*v*j^2) by ring]
  rfl

/-- Corrected geometric form of (8.20)–(8.21). A strict half-radius
cover of the band suffices even if no external center is testable. -/
theorem bandCosts_of_external (e : Θ → Θ → ℝ) (u : Y → Θ → ℝ) (ρ : ℕ → ℝ)
    (htri : ∀ y, ∀ x ∈ S, ∀ z ∈ S, e x z ≤ u y x + u y z)
    (hn : ∀ j : ℕ, J ≤ j → ∃ F : Finset Y, (F.card:ℝ) ≤ Real.exp v ∧
      StrictNet (band S d (j*r)) u (ρ j/2) F)
    (ht : ∀ j : ℕ, J ≤ j → ∀ x ∈ band S d (j*r),
      Testable P K {z | z ∈ band S d (j*r) ∧ e x z < ρ j}
        (layerDecay (6*c*v*j^2)) (layerDecay (6*c*v*j^2)))
    (hm : ∀ j : ℕ, J ≤ j → π (band S d (j*r)) ≤
      π W * ENNReal.ofReal (Real.exp (3*c*v*j^2))) :
    BandCosts P K π W S d r v c J := by
  apply bandCosts_of_symmetric _ hm
  intro j hj
  obtain ⟨F,hF,hcov⟩ := hn j hj
  exact hasTestCover_of_external hF hcov
    (fun y x hx z hz => htri y x hx.1 z hz.1) (ht j hj)

omit [MeasurableSpace Θ] in
/-- A uniform open-ball hypothesis with slack covers the closed outer
edge of each band. The multiplier 3/2 is inessential. -/
theorem exists_strictNet_band_of_local {u : Y → Θ → ℝ} {ξ : ℝ}
    (hr : 0 < r) (hn : ∀ s > r, ∃ F : Finset Y, (F.card:ℝ) ≤ Real.exp v ∧
      StrictNet {x ∈ S | d x < 2*s} u (ξ*s/3) F)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ F : Finset Y, (F.card:ℝ) ≤ Real.exp v ∧ StrictNet (band S d (j*r)) u (ξ*(j*r)/2) F := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have h : r ≤ (j:ℝ)*r := le_mul_of_one_le_left hr.le hj'
  obtain ⟨F,hF,hcov⟩ := hn (3/2*(j:ℝ)*r) (by linarith)
  rw [show ξ*(3/2*(j:ℝ)*r)/3 = ξ*(j*r)/2 by ring] at hcov
  refine ⟨F,hF,fun x hx => hcov x ⟨hx.1,?_⟩⟩
  linarith [hx.2.2]

end NonparametricBayes
