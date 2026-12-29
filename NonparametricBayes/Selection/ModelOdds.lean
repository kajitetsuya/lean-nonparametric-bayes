/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.FactorEvidence
public import NonparametricBayes.Contraction.Disintegration

/-! # Model odds, prior odds, and the two predictive measures
GV (2017), pp. 300–302. The models are complementary events
in parameter space. Their observable laws may overlap.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

def posteriorOdds (R : Kernel X Θ) (A : Set Θ) (x : X) := R x A / R x Aᶜ

theorem bayesFactor_ae_eq_rnDeriv {P Q M : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite M] (h : P+Q ≪ M) :
    bayesFactor P Q =ᵐ[P+Q] fun x => P.rnDeriv M x / Q.rnDeriv M x := by
  have hp : P ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right _
  have hq : Q ≪ P+Q := Measure.AbsolutelyContinuous.rfl.add_right' _
  filter_upwards [h.ae_le (Measure.rnDeriv_mul_rnDeriv hp),
    h.ae_le (Measure.rnDeriv_mul_rnDeriv hq),Measure.rnDeriv_pos h,
    h.ae_le (Measure.rnDeriv_lt_top (P+Q) M)] with x hx hy hz ht
  rw [← hx,← hy,Pi.mul_apply,Pi.mul_apply,ENNReal.mul_div_mul_right _ _ hz.ne' ht.ne]
  rfl

theorem odds_weight_factor_eq {a b : ℝ≥0∞} (hb : 0 < b) (ht : b ≠ ∞) (x y : ℝ≥0∞) :
    (a*x)/(b*y) = (a/b)*(x/y) := by
  rw [div_eq_mul_inv,ENNReal.mul_inv (.inl hb.ne') (.inl ht),
    div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

theorem predictive_partition_eq (π : Measure Θ) (K : Kernel Θ X)
    {A : Set Θ} (hA : MeasurableSet A) :
    (K ∘ₘ π.restrict A) + (K ∘ₘ π.restrict Aᶜ) = K ∘ₘ π := by
  ext s hs
  rw [add_apply,Measure.bind_apply hs K.aemeasurable,
    Measure.bind_apply hs K.aemeasurable,Measure.bind_apply hs K.aemeasurable,
    ← lintegral_add_measure,Measure.restrict_add_restrict_compl hA]

variable {π : Measure Θ} [IsFiniteMeasure π] {K : Kernel Θ X} [IsMarkovKernel K]
    {R : Kernel X Θ} [IsMarkovKernel R] {A : Set Θ}

theorem IsPosterior.odds_ae_eq (h : IsPosterior π K R) (hA : MeasurableSet A) :
    posteriorOdds R A =ᵐ[K ∘ₘ π] bayesFactor (K ∘ₘ π.restrict A) (K ∘ₘ π.restrict Aᶜ) := by
  have he (B : Set Θ) (hb : MeasurableSet B) :
      (K ∘ₘ π.restrict B).rnDeriv (K ∘ₘ π) =ᵐ[K ∘ₘ π] fun x => R x B := by
    rw [← h.restrict_prior_eq hb]
    exact Measure.rnDeriv_withDensity _ (R.measurable_coe hb)
  filter_upwards [he A hA,he Aᶜ hA.compl] with x hx hy
  rw [posteriorOdds,bayesFactor,predictive_partition_eq π K hA,hx,hy]

theorem IsPosterior.weighted_odds_ae_eq (h : IsPosterior π K R) (hA : MeasurableSet A)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : 0 < b) (ht : b ≠ ∞)
    (hp : K ∘ₘ π.restrict A = a • P) (hq : K ∘ₘ π.restrict Aᶜ = b • Q) :
    posteriorOdds R A =ᵐ[K ∘ₘ π] fun x => a/b * bayesFactor P Q x := by
  let T := K ∘ₘ π.restrict A
  let U := K ∘ₘ π.restrict Aᶜ
  have hm : T + U = K ∘ₘ π := predictive_partition_eq π K hA
  have hd : T + U ≪ P + Q := by
    unfold T U
    rw [hp,hq]
    exact ((Measure.AbsolutelyContinuous.rfl.add_right _).smul_left a).add_left
      ((Measure.AbsolutelyContinuous.rfl.add_right' _).smul_left b)
  apply (h.odds_ae_eq hA).trans
  rw [← hm]
  apply (bayesFactor_ae_eq_rnDeriv hd).trans
  filter_upwards [hd.ae_le (Measure.rnDeriv_smul_left_of_ne_top P (P+Q) ha),
    hd.ae_le (Measure.rnDeriv_smul_left_of_ne_top Q (P+Q) ht)] with x h₁ h₂
  unfold T U
  rw [hp,hq,h₁,h₂,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact odds_weight_factor_eq hb ht _ _

end NonparametricBayes
