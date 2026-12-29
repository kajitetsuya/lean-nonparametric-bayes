/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.PosteriorBridge
import NonparametricBayes.SpeciesSampling.ProcessOscillation
import NonparametricBayes.SpeciesSampling.GammaDomination

/-! # Parts of the scaled sum for the Pitman–Yor posterior
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. The scaled sum has a part from the observations, a part from the first random measure, a part from the other random measures, and a remainder that depends on the class only through means. The laws of the parts are given.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture OuterTest GammaMoments

theorem sum_first {K : ℕ} (hK : 0 < K) (u : Fin K → ℝ) : ∑ k, u k = u ⟨0,hK⟩+∑ j : Fin (K-1), u ⟨j+1,by omega⟩ := by
  obtain ⟨k,rfl⟩ : ∃ k, K = k+1 := ⟨K-1,by omega⟩
  exact Fin.sum_univ_succ u

/-- The parts of a centered sum. -/
theorem centered_split_eq {n K : ℕ} (hK : 0 < K) (w a v : Fin n → ℝ) (w' b r : Fin K → ℝ)
    (p g c : ℝ) (hc : (∑ i, a i+∑ k, b k)*c = ∑ i, a i*v i+g*∑ k, b k) :
    ∑ i, w i*(v i-c)+∑ k, w' k*(r k-c) = ∑ i, (w i-a i)*(v i-p)+w' ⟨0,hK⟩*(r ⟨0,hK⟩-g)+∑ j : Fin (K-1), w' ⟨j+1,by omega⟩*(r ⟨j+1,by omega⟩-g)
      +(p-c)*(∑ i, w i-∑ i, a i)+(g-c)*(∑ k, w' k-∑ k, b k) := by
  have h₁ : w' ⟨0,hK⟩*(r ⟨0,hK⟩-g)+∑ j : Fin (K-1), w' ⟨j+1,by omega⟩*(r ⟨j+1,by omega⟩-g) = ∑ k, w' k*(r k-g) := (sum_first hK fun k => w' k*(r k-g)).symm
  rw [add_assoc (∑ i, (w i-a i)*(v i-p)),h₁]
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,← Finset.sum_mul]
  linear_combination -hc

/-- The mean distance of the sum of independent gamma variables to its mean. -/
theorem lintegral_pi_gammaCell_le {I : Type*} [Fintype I] (a : I → ℝ≥0) : ∫⁻ w, ‖∑ i, w i-∑ i,
    (a i : ℝ)‖ₑ ∂(Measure.pi fun i => gammaCell (a i)) ≤ ENNReal.ofReal √(∑ i, (a i : ℝ)) := by
  let b := ∑ i, a i
  have hb : (b : ℝ) = ∑ i, (a i : ℝ) := NNReal.coe_sum _ _
  have h₁ : ∫⁻ w, ‖∑ i, w i-∑ i, (a i : ℝ)‖ₑ ∂(Measure.pi fun i => gammaCell (a i)) = ∫⁻ y, ‖y-b‖ₑ ∂gammaCell b := by
    rw [← map_sum_eq_gammaCell,lintegral_map (by fun_prop) (by fun_prop),hb]
  have h₂ : MemLp (fun y : ℝ => y-b) 2 (gammaCell b) := (gamma_memLp b).sub (memLp_const _)
  have h₃ : eLpNorm (fun y : ℝ => y-b) 1 (gammaCell b) ≤ eLpNorm (fun y : ℝ => y-b) 2 (gammaCell b) := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  rw [h₁,← eLpNorm_one_eq_lintegral_eNorm h₂.aestronglyMeasurable,← hb]
  refine h₃.trans_eq ?_
  rw [h₂.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h₄ : ∫ y, ‖y-(b : ℝ)‖^(2 : ℝ≥0∞).toReal ∂gammaCell b = b := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
        (DirichletAverages.integral_gammaCell_eq b)
    simp
  rw [h₄,Real.sqrt_eq_rpow]
  norm_num

variable {S : Type*} [MeasurableSpace S] (s : StickParameters) (G : Measure S) [hG : IsProbabilityMeasure G] (ω : ℕ → S)

/-- The random measures after the first one have this law. -/
abbrev baseLaw (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] : Measure (ProbabilityMeasure S) := (withConcentration s s.discount).law G

/-- The place of an observation in the row. -/
def pointIndex (n : ℕ) (i : Fin n) : Fin (size ω n) := finSumFinEquiv (Sum.inl i)

/-- The place of a random measure in the row. -/
def processIndex (n : ℕ) (k : Fin (distinctCount (prefixSample n ω))) : Fin (size ω n) := finSumFinEquiv (Sum.inr k)

omit [MeasurableSpace S] in
theorem sum_index {n : ℕ} (u : Fin (size ω n) → ℝ) : ∑ i, u i = ∑ i, u (pointIndex ω n i)+∑ k, u (processIndex ω n k) :=
  (Equiv.sum_comp finSumFinEquiv u).symm.trans (Fintype.sum_sum_type _)

omit [MeasurableSpace S] in
theorem shapes_eq_observationShape (n : ℕ) (i : Fin n) : shapes s ω n (pointIndex ω n i) =
    observationShape s (prefixSample n ω) i := by
  unfold shapes pointIndex
  rw [Equiv.symm_apply_apply]
  rfl

omit [MeasurableSpace S] in
theorem shapes_eq_processShape (n : ℕ) (k : Fin (distinctCount (prefixSample n ω))) :
    shapes s ω n (processIndex ω n k) = processShape s k := by
  unfold shapes processIndex
  rw [Equiv.symm_apply_apply]
  rfl

theorem laws_eq_dirac_pointMass (n : ℕ) (i : Fin n) : laws s G ω n (pointIndex ω n i) =
    Measure.dirac (pointMass (ω i)) := by
  unfold laws pointIndex
  rw [Equiv.symm_apply_apply]
  rfl

theorem laws_eq_processLaw (n : ℕ) (k : Fin (distinctCount (prefixSample n ω))) :
    laws s G ω n (processIndex ω n k) = processLaw s G k := by
  unfold laws processIndex
  rw [Equiv.symm_apply_apply]
  rfl

/-- The weights of the observations. -/
theorem measurePreserving_point_weights (n : ℕ) :
    MeasurePreserving
      (fun x : Fin (size ω n) → ℝ × ProbabilityMeasure S => fun i => (x (pointIndex ω n i)).1)
        (rowLaw (shapes s ω) (laws s G ω) n)
          (Measure.pi fun i => gammaCell (observationShape s (prefixSample n ω) i)) := by
  have h₁ : Function.Injective (pointIndex ω n) := fun i j h => Sum.inl_injective (finSumFinEquiv.injective h)
  have h₂ := measurePreserving_select (fun i => (gammaCell (shapes s ω n i)).prod (laws s G ω n i)) h₁
  have h₃ : MeasurePreserving (fun z : Fin n → ℝ × ProbabilityMeasure S => fun i => (z i).1) (Measure.pi fun i => (gammaCell (shapes s ω n (pointIndex ω n i))).prod (laws s G ω n (pointIndex ω n i))) (Measure.pi fun i => gammaCell (observationShape s (prefixSample n ω) i)) :=
    measurePreserving_pi _ _ fun i => by
      rw [shapes_eq_observationShape]
      exact measurePreserving_fst
  exact h₃.comp h₂

/-- The weights of the random measures. -/
theorem measurePreserving_process_weights (n : ℕ) :
    MeasurePreserving
      (fun x : Fin (size ω n) → ℝ × ProbabilityMeasure S => fun k => (x (processIndex ω n k)).1)
        (rowLaw (shapes s ω) (laws s G ω) n)
          (Measure.pi fun k :
            Fin (distinctCount (prefixSample n ω)) => gammaCell (processShape s k)) := by
  have h₁ : Function.Injective (processIndex ω n) := fun i j h => Sum.inr_injective (finSumFinEquiv.injective h)
  have h₂ := measurePreserving_select (fun i => (gammaCell (shapes s ω n i)).prod (laws s G ω n i)) h₁
  have h₃ : MeasurePreserving (fun z : Fin (distinctCount (prefixSample n ω)) → ℝ × ProbabilityMeasure S => fun i => (z i).1) (Measure.pi fun i => (gammaCell (shapes s ω n (processIndex ω n i))).prod (laws s G ω n (processIndex ω n i))) (Measure.pi fun k : Fin (distinctCount (prefixSample n ω)) => gammaCell (processShape s k)) :=
    measurePreserving_pi _ _ fun i => by
      rw [shapes_eq_processShape]
      exact measurePreserving_fst
  exact h₃.comp h₂

/-- The first random measure and its weight. -/
theorem measurePreserving_rowLaw {n : ℕ} (hK : 0 < distinctCount (prefixSample n ω)) :
    MeasurePreserving
      (fun x : Fin (size ω n) → ℝ × ProbabilityMeasure S => x (processIndex ω n ⟨0,hK⟩))
        (rowLaw (shapes s ω) (laws s G ω) n)
    ((gammaCell (s.concentration+s.discount).toNNReal).prod ((withConcentration s (s.concentration+s.discount)).law G)) := by
  have h₁ := measurePreserving_eval (fun i => (gammaCell (shapes s ω n i)).prod (laws s G ω n i)) (processIndex ω n ⟨0,hK⟩)
  rwa [shapes_eq_processShape,laws_eq_processLaw] at h₁

/-- The other random measures and their weights. -/
theorem measurePreserving_other_processes (n : ℕ) :
    MeasurePreserving (fun x : Fin (size ω n) → ℝ × ProbabilityMeasure S =>
      (fun j : Fin (distinctCount (prefixSample n ω)-1) => (x (processIndex ω n ⟨j+1,by omega⟩)).2,fun j : Fin (distinctCount (prefixSample n ω)-1) => (x (processIndex ω n ⟨j+1,by omega⟩)).1))
    (rowLaw (shapes s ω) (laws s G ω) n) ((Measure.pi fun _ => baseLaw s G).prod (Measure.pi fun _ => gammaCell s.discount.toNNReal)) := by
  let e (j : Fin (distinctCount (prefixSample n ω)-1)) := processIndex ω n ⟨j+1,by omega⟩
  have h₁ : Function.Injective e := fun i j h => Fin.ext (Nat.succ_injective (Fin.mk.inj (Sum.inr_injective (finSumFinEquiv.injective h))))
  have h₂ := measurePreserving_select (fun i => (gammaCell (shapes s ω n i)).prod (laws s G ω n i)) h₁
  have h₃ : (fun j => (gammaCell (shapes s ω n (e j))).prod (laws s G ω n (e j))) = fun _ => (gammaCell s.discount.toNNReal).prod (baseLaw s G) := by
    funext j
    unfold e
    rw [shapes_eq_processShape,laws_eq_processLaw]
    rfl
  rw [h₃] at h₂
  have h₄ := measurePreserving_arrowProdEquivProdArrow ℝ (ProbabilityMeasure S) (Fin (distinctCount (prefixSample n ω)-1)) (fun _ => gammaCell s.discount.toNNReal) (fun _ => baseLaw s G)
  exact Measure.measurePreserving_swap.comp (h₄.comp h₂)

/-- The random measures at the observations are point masses. -/
theorem ae_snd_eq_pointMass [StandardBorelSpace S] (n : ℕ) :
    ∀ᵐ x ∂rowLaw (shapes s ω) (laws s G ω) n, ∀ i : Fin n, (x (pointIndex ω n i)).2 =
      pointMass (ω i) := by
  refine ae_all_iff.mpr fun i => ?_
  have h₁ := measurePreserving_eval (fun i => (gammaCell (shapes s ω n i)).prod (laws s G ω n i)) (pointIndex ω n i)
  rw [laws_eq_dirac_pointMass] at h₁
  have h₂ : ∀ᵐ P ∂Measure.dirac (pointMass (ω i)), P = pointMass (ω i) := (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
  exact h₁.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae h₂)

end NonparametricBayes.PosteriorArray
end
