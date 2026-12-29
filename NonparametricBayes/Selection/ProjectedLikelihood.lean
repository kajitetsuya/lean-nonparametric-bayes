/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! # Bayes factors along arbitrary generating filtrations
GV (2017), Theorem 10.24, p. 300. Finite observation
likelihoods are measured relative to the sum of the two
predictives. No domination between the two laws is assumed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

def bayesFactor {X : Type*} [MeasurableSpace X] (P Q : Measure X) (x : X) :=
  P.rnDeriv (P+Q) x / Q.rnDeriv (P+Q) x

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : ℕ → Type*} [mX : ∀ n, MeasurableSpace (X n)]
    {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {Y : ∀ n, Ω → X n} {F : Filtration ℕ mΩ}

theorem ae_tendsto_projected_likelihood (hp : P ≪ Q) (hy : ∀ n, Measurable (Y n))
    (hf : ∀ n, (mX n).comap (Y n) = F n) (hg : (⨆ n, F n) = mΩ) :
    ∀ᵐ z ∂Q, Tendsto (fun n => (P.map (Y n)).rnDeriv (Q.map (Y n)) (Y n z))
      atTop (𝓝 (P.rnDeriv Q z)) := by
  have hm : StronglyMeasurable[⨆ n, F n] (fun z => (P.rnDeriv Q z).toReal) := by
    rw [hg]
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
  have ht := Measure.integrable_toReal_rnDeriv.tendsto_ae_condExp (ℱ := F) hm
  have he (n : ℕ) := toReal_rnDeriv_map hp (hy n)
  simp_rw [hf] at he
  have hn (n : ℕ) := ae_of_ae_map (hy n).aemeasurable
    (Measure.rnDeriv_ne_top (P.map (Y n)) (Q.map (Y n)))
  filter_upwards [ht,ae_all_iff.mpr he,ae_all_iff.mpr hn,Measure.rnDeriv_ne_top P Q]
    with z hz he' hn' hf'
  have hh := ENNReal.tendsto_ofReal (hz.congr fun n => (he' n).symm)
  rw [ENNReal.ofReal_toReal hf'] at hh
  exact hh.congr fun n => ENNReal.ofReal_toReal (hn' n)

theorem tendsto_bayesFactor_singular (hs : P ⟂ₘ Q) (hy : ∀ n, Measurable (Y n))
    (hf : ∀ n, (mX n).comap (Y n) = F n) (hg : (⨆ n, F n) = mΩ) :
    (∀ᵐ z ∂P, Tendsto (fun n => bayesFactor (P.map (Y n)) (Q.map (Y n)) (Y n z))
      atTop (𝓝 ∞)) ∧
    (∀ᵐ z ∂Q, Tendsto (fun n => bayesFactor (P.map (Y n)) (Q.map (Y n)) (Y n z))
      atTop (𝓝 0)) := by
  have hp : P ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right _
  have hq : Q ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right' _
  have ht := ae_tendsto_projected_likelihood hp hy hf hg
  have hu := ae_tendsto_projected_likelihood hq hy hf hg
  have h₁ : P.rnDeriv (P+Q) =ᵐ[P] 1 :=
    (Measure.rnDeriv_add_right_of_mutuallySingular hs).trans (Measure.rnDeriv_self _)
  have h₂ : Q.rnDeriv (P+Q) =ᵐ[Q] 1 := by
    rw [add_comm]
    exact (Measure.rnDeriv_add_right_of_mutuallySingular hs.symm).trans (Measure.rnDeriv_self _)
  have h₃ := Measure.rnDeriv_eq_zero_of_mutuallySingular hs.symm hp
  have h₄ := Measure.rnDeriv_eq_zero_of_mutuallySingular hs hq
  have hj (n) := (Measure.map_add P Q (hy n)).symm
  simp_rw [bayesFactor,hj]
  constructor
  · filter_upwards [hp.ae_le ht,hp.ae_le hu,h₁,h₃] with z hz hw ha hb
    rw [ha,Pi.one_apply] at hz
    rw [hb,Pi.zero_apply] at hw
    simpa only [ENNReal.inv_zero,one_mul,div_eq_mul_inv] using
      ENNReal.Tendsto.mul hz (Or.inl one_ne_zero) hw.inv (Or.inr ENNReal.one_ne_top)
  filter_upwards [hq.ae_le ht,hq.ae_le hu,h₄,h₂] with z hz hw ha hb
  rw [ha,Pi.zero_apply] at hz
  rw [hb,Pi.one_apply] at hw
  simpa only [inv_one,zero_mul,div_eq_mul_inv] using
    ENNReal.Tendsto.mul hz (Or.inr (by simp)) hw.inv (Or.inr ENNReal.zero_ne_top)

end NonparametricBayes
