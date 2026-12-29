/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianInformation
public import NonparametricBayes.Testing.Recenter
public import NonparametricBayes.GaussianProcess.IndividualTests

/-! # Gaussian priors in dominated iid experiments
GV (2017), Theorem 11.21, pp. 321–322. The Banach radius and
the squared statistical budget are separate. Bounds are stated
for any posterior version, before passing to a limit.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Metric
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- The sum of exponential and Chebyshev errors at the quadratic budget `t`. -/
def quadraticError (t : ℝ) :=
  ENNReal.ofReal (exp (-t)) + ENNReal.ofReal (1/t) + ENNReal.ofReal (2 * exp (-t))

theorem tendsto_quadraticError : Tendsto quadraticError atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => ENNReal.ofReal (exp (-t))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_exp_neg_atTop_nhds_zero
  have h₂ : Tendsto (fun t : ℝ => ENNReal.ofReal (1/t)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id))
  have h₃ : Tendsto (fun t : ℝ => ENNReal.ofReal (2*exp (-t))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
  have hh := (h₁.add h₂).add h₃
  rw [zero_add,zero_add] at hh
  exact hh

theorem tendsto_quadratic {ι : Type*} {l : Filter ι} {t : ι → ℝ} {p : ι → ℝ≥0∞}
    (ht : Tendsto t l atTop) (hp : ∀ᶠ i in l, p i ≤ quadraticError (t i)) :
    Tendsto p l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_quadraticError.comp ht) (.of_forall fun _ => bot_le) hp

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ : Measure E} [IsGaussian μ] {w : E} {r b : ℝ}
    [MeasurableSpace X] {q : E → Measure X} [∀ y, IsProbabilityMeasure (q y)]
    {P : Measure X} [IsProbabilityMeasure P] {n : ℕ}
    {K : Kernel E (Fin n → X)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X) E} [IsMarkovKernel R] {A : Set E}

theorem IsPosterior.gaussian_iid_far_le (hR : IsPosterior μ K R)
    (hK : ∀ y, K y = sampleLaw (q y) n)
    {ν : Measure X} [SigmaFinite ν] (hp : P ≪ ν) (hq : ∀ y, q y ≪ ν)
    (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support) (hr : 0 < r)
    (hb : 0 ≤ b) (hn : 0 < n*b) (h : gaussianConcentration μ w r ≤ n*b)
    (hk : ∀ y ∈ ball w (2*r), InKLRegion P (q y) (ENNReal.ofReal b) (ENNReal.ofReal b))
    (hl : ∀ y z, dist y z ≤ 6*r → (hellingerSq (q y) (q z)).toReal ≤ 24*b)
    (ha : MeasurableSet A) (hd : ∀ y ∈ A, 720*b ≤ (hellingerSq P (q y)).toReal) :
    (∫⁻ x, R x A ∂sampleLaw P n) ≤ quadraticError (n*b) := by
  obtain ⟨S,F,_,_,hF,hsize,hs,hm⟩ := gaussian_sieve hc hw hr hn (C := 4) (by norm_num) h
  have he := hF.hasCells hsize (d := dist)
    (fun y _ x _ z _ => by rw [dist_comm y x];exact dist_triangle _ _ _)
  obtain ⟨N,U,hN,hu,hdiam⟩ := he
  have hv : HasCells S (fun y z => (hellingerSq (q y) (q z)).toReal) (24*b) (n*(24*b)) := by
    refine ⟨N,U,hN.trans_eq (congrArg exp (by ring)),hu,?_⟩
    intro i y hy z hz
    exact hl y z (by linarith [hdiam i y hy z hz])
  refine hR.individual_quadratic_le ha measurableSet_ball hn hm ?_ hs prob_le_one ?_
  · intro y hy
    have hi := exists_iid_information hb n (hk y hy)
    unfold centeredLogMoment at hi ⊢
    rw [hK]
    exact hi
  have ht := hasTestCover_iid (K := K) (A := A) (B := 4) q (fun y _ => hK y) hp
    (fun y _ => hq y) (by positivity) hv (fun y hy => by linarith [hd y hy.1])
  exact ht.testable (by linarith) (by linarith)

theorem IsPosterior.gaussian_iid_rare_le (hR : IsPosterior μ K R)
    (hK : ∀ y, K y = sampleLaw (q y) n)
    (hc : (∫ y, y ∂μ) = 0) (hw : w ∈ μ.support) (hr : 0 < r)
    (hb : 0 ≤ b) (hn : 0 < n*b) (h : gaussianConcentration μ w r ≤ n*b)
    (hk : ∀ y ∈ ball w (2*r), InKLRegion P (q y) (ENNReal.ofReal b) (ENNReal.ofReal b))
    (ha : MeasurableSet A) (hs : μ A ≤ ENNReal.ofReal (exp (-(4*(n*b))))) :
    (∫⁻ x, R x A ∂sampleLaw P n) ≤ quadraticError (n*b) := by
  have hm := (gaussian_concentration_mass hc hw hr h).2
  refine hR.individual_quadratic_le (S := Aᶜ) ha measurableSet_ball hn hm ?_ ?_ prob_le_one ?_
  · intro y hy
    have hi := exists_iid_information hb n (hk y hy)
    unfold centeredLogMoment at hi ⊢
    rw [hK]
    exact hi
  · rw [compl_compl]
    exact hs
  exact ⟨0,measurable_const,fun _ => bot_le,by simp,fun _ hy => (hy.2 hy.1).elim⟩

end NonparametricBayes
