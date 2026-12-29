/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.DesignDistance

/-! # Standardized Gaussian regression bands
GV (2017), Theorem 8.26, p. 212. Preserve the prior growth
coefficient 1/16 at the standardized distance by projecting toward
external centers without requiring them to be in the band.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes

theorem gaussian_band_costs {ι Θ Y : Type*} [Fintype ι] [MeasurableSpace Θ]
    (m : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (q : Θ → ι → ℝ) (u : Y → ι → ℝ)
    {K : Kernel Θ (ι → ℝ)} {S W : Set Θ} {π : Measure Θ}
    (hK : ∀ θ ∈ S, K θ = normalProduct (q θ) (fun _ => v))
    {r : ℝ} (hr : 0 < r) {J : ℕ} (hj : 1 ≤ J)
    (hn : ∀ s > r, ∃ F : Finset Y, (F.card:ℝ) ≤ Real.exp (Fintype.card ι*r^2) ∧
      StrictNet {θ ∈ S | designDistance m (q θ) v < 2*s}
        (fun y θ => designDistance (u y) (q θ) v) (s/2) F)
    (hm : ∀ j : ℕ, J ≤ j →
      π (band S (fun θ => designDistance m (q θ) v) (j*r)) ≤
        π W * ENNReal.ofReal (Real.exp (Fintype.card ι*r^2*j^2/16))) :
    BandCosts (normalProduct m (fun _ => v)) K π W S
      (fun θ => designDistance m (q θ) v) r (Fintype.card ι*r^2) (1/144) J := by
  classical
  intro j hJ
  let s := (j:ℝ)*r
  have h1 : r ≤ s := le_mul_of_one_le_left hr.le (by exact_mod_cast hj.trans hJ)
  have hs : 0 < s := hr.trans_le h1
  obtain ⟨F,hF,hcov⟩ := hn (9/8*s) (by linarith)
  let A := band S (fun θ => designDistance m (q θ) v) s
  let U := fun y : ↥F => {θ | designDistance (u y) (q θ) v < 9/16*s}
  let b := layerDecay (Fintype.card ι*s^2/12)
  have hu : ∀ θ ∈ A, ∃ y, θ ∈ U y := by
    intro θ hθ
    obtain ⟨y,hy,h⟩ := hcov θ ⟨hθ.1,hθ.2.2.trans_lt (by linarith)⟩
    exact ⟨⟨y,hy⟩,h.trans_eq (by ring)⟩
  have ht (y : ↥F) : Testable (normalProduct m (fun _ => v)) K (A ∩ U y) b b :=
    testable_normal_design_test m (u y) hv q (fun θ hθ => hK θ (by exact hθ.1.1)) hs
      (fun _ hθ => by exact ⟨hθ.1.2.1.le,le_of_lt hθ.2⟩)
  obtain ⟨φ,hφ,hb,hsize,hmiss⟩ := testable_of_cover U hu (fun _ => b) ht
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hsize
  refine ⟨F.card,b,hF,⟨φ,hφ,hb,hsize.trans (mul_le_mul' le_rfl ?_),hmiss⟩,?_⟩
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    unfold s
    linarith [show 0 ≤ (Fintype.card ι:ℝ)*r^2*j^2 by positivity]
  refine (mul_le_mul' le_rfl (hm j hJ)).trans_eq ?_
  unfold b layerDecay s
  rw [mul_left_comm,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  congr 3
  ring

end NonparametricBayes
