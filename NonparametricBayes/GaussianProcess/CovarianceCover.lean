/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.MixedTubes
public import NonparametricBayes.Testing.Recenter

/-! # Covering a mixture by finitely many comparison laws
GV (2017), display (11.25), pp. 345–346. Use a finite set
of Gaussian laws approximating the dual standard deviations
in one direction. No order on the parameter is required and
the approximating index need not be measurable.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Metric Set
open scoped ENNReal
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ ν : Measure E} [IsGaussian μ] [IsGaussian ν]
    {M b r s t : ℝ}

/-- Approximate comparison of Gaussian covariance bodies, allowing
a uniform additive tolerance in the ambient dual norm. -/
theorem exists_mem_shiftBody_and_dist_lt (hμ : (∫ x, x ∂μ) = 0) (hν : (∫ x, x ∂ν) = 0)
    (hb : 0 ≤ b) (hs : 0 ≤ s)
    (h : ∀ L : StrongDual ℝ E, M*dualSize μ L ≤ b*dualSize ν L + s*‖L‖)
    {x : E} (hx : x ∈ shiftBody μ M) (hr : s < r) :
    ∃ y ∈ shiftBody ν b, dist x y < r := by
  by_contra! hn
  obtain ⟨L,hL,he⟩ := exists_shiftBody_separation hν hb (hs.trans_lt hr) hn
  have hh := (le_abs_self (L x)).trans (shiftBody_dual_le hμ (subset_closure hx) L)
  linarith [h L,mul_le_mul_of_nonneg_left hL hs]

theorem exists_shiftBody_net (hc : (∫ x, x ∂μ) = 0) (hr : 0 < r)
    (h : ENNReal.ofReal (exp (-t)) ≤ μ (ball 0 r)) (b : ℝ) :
    ∃ F : Finset E, StrictNet (shiftBody μ b) dist (2*r) F ∧
      (F.card:ℝ) ≤ exp (b^2/2+t) := by
  have hp (F) (hf : IsPacking (shiftBody μ b) dist (2*r) F) :=
    packing_le_of_ball_mass (shiftBody_mass_le hc h) hf
  obtain ⟨F,hf,hn,_,_⟩ := exists_packing_net (S := shiftBody μ b)
    (N := ⌊exp (b^2/2+t)⌋₊) (d := dist) (r := 2*r)
    (fun _ _ => by rw [dist_self]; positivity) (fun _ _ _ _ => dist_comm _ _)
    (fun F hF => Nat.le_floor (hp F hF))
  exact ⟨F,hn,hp F hf⟩

variable {A J : Type*} [MeasurableSpace A] [Fintype J] {K : Kernel A E} {G : Set A}

theorem exists_coe_le_mixedBody (ρ : J → Measure E) [∀ i, IsGaussian (ρ i)]
    (hc : ∀ i, (∫ x, x ∂ρ i) = 0) (hr : 0 < r) (hb : 0 ≤ b)
    (hp : ∀ i, ENNReal.ofReal (exp (-t)) ≤ ρ i (ball 0 r))
    (h : ∀ a ∈ G, IsGaussian (K a) ∧ (∫ x, x ∂K a) = 0 ∧
      ∃ i, ∀ L : StrongDual ℝ E, M*dualSize (K a) L ≤ b*dualSize (ρ i) L + r*‖L‖) :
    ∃ F : Finset E, (F : Set E) ⊆ mixedBody K G M ∧
      StrictNet (mixedBody K G M) dist (8*r) F ∧
      (F.card:ℝ) ≤ Fintype.card J * exp (b^2/2+t) := by
  classical
  choose F hf he using fun i => exists_shiftBody_net (hc i) hr (hp i) b
  let U := Finset.univ.biUnion F
  have hh : StrictNet (mixedBody K G M) dist (4*r) U := by
    intro x hx
    obtain ⟨a,ha,hy⟩ := mem_iUnion₂.mp hx
    obtain ⟨hg,hc',i,hi⟩ := h _ ha
    obtain ⟨y,hz,hd⟩ :=
        exists_mem_shiftBody_and_dist_lt hc' (hc i) hb hr.le hi hy (by linarith : r < 2*r)
    obtain ⟨z,hz',hu⟩ := hf i y hz
    exact ⟨z,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz'⟩,
      by linarith [dist_comm x y,dist_triangle z y x]⟩
  obtain ⟨D,hd,hn,hD⟩ := hh.exists_recenter (Subset.refl _) (d := dist)
    (fun y _ x _ z _ => by rw [dist_comm y x]; exact dist_triangle _ _ _)
  rw [show 4*r+4*r = 8*r by ring] at hn
  have hu : U.card ≤ ∑ i, (F i).card := Finset.card_biUnion_le
  refine ⟨D,hd,hn,le_trans (Nat.cast_le.mpr (hD.trans hu)) ?_⟩
  rw [Nat.cast_sum]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)

end NonparametricBayes
