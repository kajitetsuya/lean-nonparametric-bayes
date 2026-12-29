/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.PopulationInformation

/-! # A population regression rate for sieve priors
Jeong and Ročková, arXiv:2008.06620v5, Theorem 4, PDF p. 35. Quantitative joint mass replaces the
compact-support-only condition. Entropy is on the population
loss scale. Neither the prior nor the witness needs to factor.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

open Hellinger

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] {n : ℕ}
    {G : Measure X} [IsProbabilityMeasure G] {prior : Measure Θ} [IsProbabilityMeasure prior]
    {S W A : Set Θ} {s a b u M : ℝ} {m : X → ℝ}
    {K : Kernel Θ (Fin n → X × ℝ)} [IsMarkovKernel K]
    {R : Kernel (Fin n → X × ℝ) Θ} [IsMarkovKernel R]

/-- The integrated squared error of the regression functions plus four times the squared
difference of the scales. -/
def populationGap (G : Measure X) (q : Θ → X → ℝ) (v : Θ → ℝ) (θ η : Θ) :=
  designError G (q θ) (q η) + 4*(v θ-v η)^2

theorem toReal_hellingerSq_le {f g : X → ℝ} {t : ℝ} (hf : Measurable f) (hg : Measurable g)
    (ha : 0 < a) (hs : a ≤ s) (ht : a ≤ t)
    (hi : Integrable (fun x => (f x-g x)^2) G)
    (hu : 0 ≤ u) (he : designError G f g + 4*(s-t)^2 ≤ a^2*u) :
    (hellingerSq (regressionLaw G hf (fixedNoiseVariance s))
      (regressionLaw G hg (fixedNoiseVariance t))).toReal ≤ u := by
  have hs' := ha.trans_le hs
  have ht' := ha.trans_le ht
  have h :=
      toReal_hellingerSq_le_designError hf hg (designVariance_ne hs') (designVariance_ne ht') hi
  change _ ≤ (designError G f g+4*(√(s^2)-√(t^2))^2)/(√(s^2)+√(t^2))^2 at h
  rw [sqrt_sq hs'.le,sqrt_sq ht'.le] at h
  refine h.trans ((div_le_iff₀ (by positivity)).mpr (he.trans ?_))
  rw [mul_comm u]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (by linarith) _) hu

theorem randomDesign_posterior_risk_le (hR : IsPosterior prior K R)
    (hf : Measurable m) (q : Θ → X → ℝ) (hq : ∀ θ, Measurable (q θ))
    (v : Θ → ℝ) (ha : 0 < a) (hs : s ∈ Icc a b) (hu : 0 < u) (hn : 0 < n)
    (hK : ∀ θ ∈ W ∪ S, K θ = sampleLaw (regressionLaw G (hq θ) (fixedNoiseVariance (v θ))) n)
    (hv : ∀ θ ∈ W ∪ S, v θ ∈ Icc a b)
    (hM : ∀ θ ∈ W ∪ S, ∀ᵐ x ∂G, |m x-q θ x| ≤ M)
    (hW : MeasurableSet W) (hw : ENNReal.ofReal (exp (-(n*u))) ≤ prior W)
    (hi : ∀ θ ∈ W, populationCost a b M * (designError G m (q θ)+(s-v θ)^2) < u)
    (he : prior Sᶜ ≤ ENNReal.ofReal (exp (-(4*(n*u)))))
    (hc : HasCells S (populationGap G q v) (a^2*u) (n*u))
    (hA : MeasurableSet A)
    (hd : ∀ θ ∈ A ∩ S, 30*u*(6*b^2+M^2) ≤ designError G m (q θ)+(s-v θ)^2) :
    (∫⁻ y, R y A ∂sampleLaw (regressionLaw G hf (fixedNoiseVariance s)) n) ≤
      quadraticError (n*u) := by
  let P := regressionLaw G hf (fixedNoiseVariance s)
  let Q := fun θ => regressionLaw G (hq θ) (fixedNoiseVariance (v θ))
  have hs' := ha.trans_le hs.1
  have hT : 0 < (n:ℝ)*u := by positivity
  refine hR.individual_quadratic_le hA hW hT hw ?_ he prob_le_one ?_
  · intro θ hθ
    have h := exists_iid_information hu.le n
      (inKLRegion_population_witness hf (hq θ) (hM θ (.inl hθ)) ha hs (hv _ (.inl hθ)) hu (hi θ hθ))
    unfold centeredLogMoment at h ⊢
    rw [hK θ (.inl hθ)]
    exact h
  have hdom (θ) (hθ : θ ∈ A ∩ S) : Q θ ≪ P := by
    have hm : ∀ᵐ x ∂G, |q θ x-m x| ≤ M :=
      (hM θ (.inr hθ.2)).mono fun x hx => by rwa [abs_sub_comm]
    exact absolutelyContinuous_finiteKL
        (finiteKL_regressionLaw_and_toReal_kl_eq_designError (hq θ) hf
          (designVariance_ne (ha.trans_le
      (hv θ (.inr hθ.2)).1)) (designVariance_ne hs') (bounded_integrable (hq θ) hf hm)).1
  have ht : HasCells S (fun θ η => (hellingerSq (Q θ) (Q η)).toReal) u (n*u) := by
    obtain ⟨N,U,h₀,h₁,h₂⟩ := hc
    refine ⟨N,U,h₀,h₁,fun i θ hθ η hη => ?_⟩
    refine toReal_hellingerSq_le _ _ ha (hv _ (.inr hθ.1)).1 (hv _ (.inr hη.1)).1
      (bounded_integrable (hq θ) (hq η) (M := 2*M) ?_) hu.le (h₂ i _ hθ _ hη)
    filter_upwards [hM θ (.inr hθ.1),hM η (.inr hη.1)] with x hx hy
    linarith [abs_sub_le (q θ x) (m x) (q η x),abs_sub_comm (q θ x) (m x)]
  refine (hasTestCover_iid (B := 4) Q (fun θ h => hK θ (.inr h.2))
    (Measure.AbsolutelyContinuous.rfl (μ := P)) hdom hu.le ht ?_).testable (by linarith) (by linarith)
  intro θ hθ
  have h := designError_le hf (hq θ) (hM θ (.inr hθ.2))
    hs' (ha.trans_le (hv _ (.inr hθ.2)).1) hs.2 (hv _ (.inr hθ.2)).2
  have hb := hs'.trans_le hs.2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 6*b^2+M^2)
  exact le_trans (by exact le_of_eq (by ring)) ((hd θ hθ).trans h)

end NonparametricBayes.RegressionTree
