/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.LowerRate
public import NonparametricBayes.Contraction.IIDEvidence
public import NonparametricBayes.Mixture.PowerLogRate

/-! # Posterior rejection under superexponential prior decay
GV (2017), Theorem 8.35, p. 219 and Theorem 9.9, p. 241.
A single positive-mass KL witness suffices. The small sets
can be nonmeasurable, by the outer-measure version of the
prior ratio bound.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem rejects_quadratic_prior {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P : Measure X} [IsProbabilityMeasure P] {prior : Measure Θ} [IsProbabilityMeasure prior]
    {q : Θ → Measure X} [∀ θ, IsProbabilityMeasure (q θ)]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    {R : ∀ n : ℕ, Kernel (Fin n → X) Θ} [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n, IsPosterior prior (K n) (R n))
    {W : Set Θ} (hw : MeasurableSet W) (hp : 0 < prior W)
    (hK : ∀ n, ∀ θ ∈ W, K n θ = sampleLaw (q θ) n)
    {B C : ℝ} (hb : 0 < B) (hc : 0 < C)
    (hq : ∀ θ ∈ W, FiniteKL P (q θ) ∧ (kl P (q θ)).toReal ≤ B)
    {A : ℕ → Set Θ} (h : ∀ᶠ n in atTop, prior.real (A n) ≤ C*exp (-((n:ℝ)^2)/2)) :
    Rejects atTop (fun n => sampleLaw P n) R A := by
  let M := prior.real W
  have hm : 0 < M := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  let D := fun n : ℕ => (n:ℝ)/(4*B)
  let δ := fun n : ℕ => ENNReal.ofReal ((C/M)*exp (-((n:ℝ)^2/4)))
  have hD : Tendsto D atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)^2/4) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num)
    simpa only [δ,Function.comp_apply,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (C/M))
  refine rejects_of_kl_ratio hR hδ hD (t := fun n => (n:ℝ)*B) (W := fun _ => W) ?_
  filter_upwards [h] with n hn
  refine ⟨by positivity,hw,hp,?_,?_⟩
  · intro θ hθ
    obtain ⟨hf,hl⟩ := hq θ hθ
    rw [hK n θ hθ]
    refine ⟨finiteKL_pi (fun _ => hf),?_⟩
    unfold sampleLaw
    rw [kl_eq_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_natCast]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  have hs : ENNReal.ofReal M = prior W := ENNReal.ofReal_toReal (measure_ne_top _ _)
  unfold δ
  rw [← hs,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
  refine (ofReal_measureReal (measure_ne_top prior (A n))).symm.le.trans
    (ENNReal.ofReal_le_ofReal (hn.trans_eq ?_))
  rw [show -(D n*(n*B)) = -((n:ℝ)^2/4) by unfold D;field_simp,
    show -((n:ℝ)^2)/2 = -((n:ℝ)^2/4)+ -((n:ℝ)^2/4) by ring,exp_add]
  field_simp

end NonparametricBayes
