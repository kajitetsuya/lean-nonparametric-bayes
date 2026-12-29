/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianEnlargement
public import NonparametricBayes.Testing.Packing

/-! # Strict nets from a uniform lower small-ball bound
GV (2017), Theorem 11.20, pp. 319–320, especially (11.13).
Keep the packing scale independent of the enlargement radius.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Metric Set
open scoped ENNReal
namespace NonparametricBayes

section
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X} {r B : ℝ}

theorem packing_le_of_ball_mass (h : ∀ x ∈ S, ENNReal.ofReal (exp (-B)) ≤ ν (ball x r))
    {F : Finset X} (hf : IsPacking S dist (2*r) F) :
    (F.card:ℝ) ≤ exp B := by
  have hd : (F : Set X).PairwiseDisjoint (fun x => ball x r) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hz hz' => ?_
    linarith [mem_ball.mp hz,mem_ball.mp hz',hf.2 x hx y hy hxy,dist_triangle x z y,dist_comm x z]
  have ht := Finset.sum_le_sum (s := F) (fun x hx => h x (hf.1 hx))
  rw [Finset.sum_const,nsmul_eq_mul,
    ← measure_biUnion_finset hd (fun _ _ => measurableSet_ball)] at ht
  have hu := ht.trans (prob_le_one)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_one,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at hu
  exact hu

theorem exists_open_tube_net (hr : 0 < r) {s : ℝ} (hs : 0 < s)
    (h : ∀ x ∈ S, ENNReal.ofReal (exp (-B)) ≤ ν (ball x r)) :
    ∃ F : Finset X, (F : Set X) ⊆ S ∧ (F : Set X) ⊆ (⋃ x ∈ S, ball x s) ∧
      StrictNet (⋃ x ∈ S, ball x s) dist (2*r+s) F ∧ (F.card:ℝ) ≤ exp B := by
  obtain ⟨F,hf,hn,_,_⟩ := exists_packing_net (S := S) (d := dist) (r := 2*r)
    (N := ⌊exp B⌋₊) (fun _ _ => by rw [dist_self]; positivity) (fun _ _ _ _ => dist_comm _ _)
    (fun _ hp => Nat.le_floor (packing_le_of_ball_mass h hp))
  refine ⟨F,hf.1,?_,?_,packing_le_of_ball_mass h hf⟩
  · exact fun x hx => mem_iUnion₂.mpr ⟨x,hf.1 hx,mem_ball_self hs⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
  obtain ⟨z,hz,hd⟩ := hn _ hx
  exact ⟨z,hz,by linarith [mem_ball.mp hxy,dist_comm x y,dist_triangle z x y]⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ] {M r t : ℝ}

theorem shiftBody_mass_le (hc : (∫ x, x ∂μ) = 0)
    (h : ENNReal.ofReal (exp (-t)) ≤ μ (ball 0 r)) :
    ∀ y ∈ shiftBody μ M, ENNReal.ofReal (exp (-(M^2/2+t))) ≤ μ (ball y r) := by
  rintro _ ⟨L,hl,rfl⟩
  have he : dualSize μ L ^ 2 ≤ M^2 := pow_le_pow_left₀ (dualSize_nonneg μ L) hl 2
  rw [neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  exact (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))) h).trans
      (le_shifted_ball hc L r)

theorem exists_coe_le_shiftBody (hc : (∫ x, x ∂μ) = 0) (hr : 0 < r)
    (h : ENNReal.ofReal (exp (-t)) ≤ μ (ball 0 r)) {s : ℝ} (hs : 0 < s) (M : ℝ) :
    ∃ F : Finset E, (F : Set E) ⊆ shiftBody μ M ∧ (F : Set E) ⊆ covarianceTube μ M s ∧
      StrictNet (covarianceTube μ M s) dist (2*r+s) F ∧ (F.card:ℝ) ≤ exp (M^2/2+t) :=
  exists_open_tube_net hr hs (shiftBody_mass_le hc h)

end NonparametricBayes
