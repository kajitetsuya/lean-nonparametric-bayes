/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.RegressionCells
public import NonparametricBayes.GaussianProcess.GaussianRisk

/-! # Finite-sample Gaussian regression bounds
GV (2017), Theorem 11.23, p. 323. Charge the noise parameter
explicitly in both entropy and witness mass. Use the same budget
for the upper rate and for posterior rejection of small prior sets.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal
namespace NonparametricBayes
open Hellinger

theorem product_escape_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    (S : Set X) {U : Set Y} (hU : ν Uᶜ = 0) :
    (μ.prod ν) (S ×ˢ U)ᶜ ≤ μ Sᶜ := by
  have h : (S ×ˢ U)ᶜ ⊆ (Sᶜ ×ˢ univ) ∪ (univ ×ˢ Uᶜ) := by
    intro p hp
    by_cases hs : p.1 ∈ S
    · exact Or.inr ⟨mem_univ _,fun hu => hp ⟨hs,hu⟩⟩
    exact Or.inl ⟨hs,mem_univ _⟩
  refine ((measure_mono h).trans (measure_union_le _ _)).trans ?_
  rw [Measure.prod_prod,Measure.prod_prod,hU,mul_zero,add_zero,measure_univ,mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsGaussian μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {n : ℕ} {K : Kernel (E × ℝ) (Fin n → ℝ)} [IsMarkovKernel K]
    {R : Kernel (Fin n → ℝ) (E × ℝ)} [IsMarkovKernel R]
    {w : E} {s a b r T : ℝ} {q : E → Fin n → ℝ}

def regressionWitness (w : E) (s a b r : ℝ) :=
  ball w (2*r) ×ˢ (Icc a b ∩ ball s r)

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
theorem measurableSet_regressionWitness (w : E) (s a b r : ℝ) :
    MeasurableSet (regressionWitness w s a b r) :=
  measurableSet_ball.prod (measurableSet_Icc.inter measurableSet_ball)

omit [NormedSpace ℝ E] [BorelSpace E] [IsGaussian μ] [CompleteSpace E]
    [SecondCountableTopology E] in
theorem le_regressionWitness_mass
    (h : ENNReal.ofReal (exp (-(T/2))) ≤ μ (ball w (2*r)))
    (hv : ENNReal.ofReal (exp (-(T/2))) ≤ ν (Icc a b ∩ ball s r)) :
    ENNReal.ofReal (exp (-T)) ≤ (μ.prod ν) (regressionWitness w s a b r) := by
  rw [regressionWitness,Measure.prod_prod]
  refine le_trans ?_ (mul_le_mul' h hv)
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,show -(T/2)+ -(T/2) = -T by ring]

attribute [local instance] isProbabilityMeasure_fixedRegressionLaw

omit [NormedSpace ℝ E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
theorem exists_regressionWitness_information (ha : 0 < a) (hs : s ∈ Icc a b)
    (hq : ∀ x y, designSum (q x) (q y) = n*(dist x y)^2)
    (hk : ∀ x : E × ℝ, x.2 ∈ Icc a b → K x = fixedRegressionLaw (q x.1) x.2)
    (hu : 5*scaleCost a b*(n*r^2) ≤ T) :
    ∀ x ∈ regressionWitness w s a b r, ∃ hf : FiniteKL (fixedRegressionLaw (q w) s) (K x),
      (kl (fixedRegressionLaw (q w) s) (K x)).toReal ≤ T ∧
      centeredLogMoment (fixedRegressionLaw (q w) s) (K x) 2 hf ≤ ENNReal.ofReal T := by
  intro x hx
  have hd : dist w x.1 ≤ 2*r := by rw [dist_comm];exact (mem_ball.mp hx.1).le
  have hv : |s-x.2| ≤ r := by rw [← Real.dist_eq,dist_comm];exact (mem_ball.mp hx.2.2).le
  have hm := exists_regression_information (q w) (q x.1) ha hs hx.2.1 (T := T)
  rw [Fintype.card_fin] at hm
  have hh : designSum (q w) (q x.1) + n*(s-x.2)^2 ≤ 5*(n*r^2) := by
    rw [hq]
    have he := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at he
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)]
  have h := hm ((mul_le_mul_of_nonneg_left hh (scaleCost_nonneg _ _)).trans (by linarith))
  unfold centeredLogMoment at h ⊢
  rw [hk x hx.2.1]
  exact h

theorem IsPosterior.regression_far_le (hR : IsPosterior (μ.prod ν) K R)
    (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support)
    (ha : 0 < a) (hs : s ∈ Icc a b) (hν : ν (Icc a b)ᶜ = 0)
    (hq : ∀ x y, designSum (q x) (q y) = n*(dist x y)^2)
    (hk : ∀ x : E × ℝ, x.2 ∈ Icc a b → K x = fixedRegressionLaw (q x.1) x.2)
    (hr : 0 < r) (ht : 0 < T)
    (hφ : gaussianConcentration μ w r ≤ T/2)
    (hv : ENNReal.ofReal (exp (-(T/2))) ≤ ν (Icc a b ∩ ball s r))
    (hu : 5*scaleCost a b*(n*r^2) ≤ T)
    (hb : (binCount b r:ℝ) ≤ exp T) (hd : 40*(n*r^2) ≤ a^2*T)
    {A : Set (E × ℝ)} (hA : MeasurableSet A)
    (hsep : ∀ x ∈ A, 1024*b^2*T ≤ n*(dist w x.1)^2 ∨ 1024*b^2*T ≤ n*(s-x.2)^2) :
    (∫⁻ y, R y A ∂fixedRegressionLaw (q w) s) ≤ quadraticError T := by
  obtain ⟨S,F,_,_,hf,he,hout,hin⟩ :=
    gaussian_sieve hc hw hr (half_pos ht) (C := 8) (by norm_num) hφ
  rw [show 6*8*(T/2) = 24*T by ring] at he
  rw [show 8*(T/2) = 4*T by ring] at hout
  have hcells := hasCells_prod_Icc ha hr hq hf he hb hd
  have htests := hasTestCover_fixedRegressionLaw ha hs ht.le hk hcells
    (w := w) (A := A) (fun x hx => by rw [hq];exact hsep x hx)
  exact hR.individual_quadratic_le hA (measurableSet_regressionWitness w s a b r) ht
    (le_regressionWitness_mass hin hv) (exists_regressionWitness_information ha hs hq hk hu)
    ((product_escape_le S hν).trans hout) prob_le_one (htests.testable (by linarith) (by linarith))

theorem IsPosterior.regression_rare_le (hR : IsPosterior (μ.prod ν) K R)
    (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support)
    (ha : 0 < a) (hs : s ∈ Icc a b)
    (hq : ∀ x y, designSum (q x) (q y) = n*(dist x y)^2)
    (hk : ∀ x : E × ℝ, x.2 ∈ Icc a b → K x = fixedRegressionLaw (q x.1) x.2)
    (hr : 0 < r) (ht : 0 < T)
    (hφ : gaussianConcentration μ w r ≤ T/2)
    (hv : ENNReal.ofReal (exp (-(T/2))) ≤ ν (Icc a b ∩ ball s r))
    (hu : 5*scaleCost a b*(n*r^2) ≤ T)
    {δ : ℝ} (hδ : 0 < δ) (hψ : 4*T ≤ gaussianConcentration μ w δ) :
    (∫⁻ y, R y (ball w δ ×ˢ univ) ∂fixedRegressionLaw (q w) s) ≤ quadraticError T := by
  have hin := (gaussian_concentration_mass hc hw hr hφ).2
  refine hR.individual_quadratic_le (S := (ball w δ ×ˢ univ)ᶜ)
    (measurableSet_ball.prod MeasurableSet.univ) (measurableSet_regressionWitness w s a b r) ht
    (le_regressionWitness_mass hin hv) (exists_regressionWitness_information ha hs hq hk hu) ?_
      prob_le_one ?_
  · rw [compl_compl,Measure.prod_prod,measure_univ,mul_one]
    exact gaussian_ball_le hc hw hδ hψ
  exact ⟨0,measurable_const,fun _ => bot_le,by simp,fun _ hy => (hy.2 hy.1).elim⟩

end NonparametricBayes
