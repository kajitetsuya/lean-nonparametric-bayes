/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SequenceCoupling
public import NonparametricBayes.Fractional.SwapProducts

/-! # A measurable extended squared radius
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, equations (2.4) and (3.1), pp. 5–7. An extended sum distinguishes infinite energy from zero. The weights can be any summable variances.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open WhiteNoise
open scoped Topology

/-- Real sequences, used both as parameters and as observations. -/
abbrev Seq := ℕ → ℝ

def energy (w : ℕ → ℝ≥0) (z : Seq) :=
  ∑' i, ENNReal.ofReal ((w i:ℝ)*z i^2)

def radial (w : ℕ → ℝ≥0) (z : Seq) := (energy w z).toReal

theorem energy_measurable : Measurable (Function.uncurry energy) :=
  Measurable.tsum fun i => by fun_prop

theorem radial_measurable (w : ℕ → ℝ≥0) : Measurable (radial w) :=
  (show Measurable (energy w) from Measurable.tsum fun i => by fun_prop).ennreal_toReal

theorem ae_energy_ne_top {w : ℕ → ℝ≥0} (hw : Summable fun i => (w i:ℝ)) :
    ∀ᵐ z ∂standard ℕ, energy w z ≠ ⊤ :=
  (ae_finiteEnergy_standard w hw).mono fun _ hz => energy_iff.mp hz

theorem energy_mono {v w : ℕ → ℝ≥0} (h : v ≤ w) (z : Seq) :
    energy v z ≤ energy w z :=
  tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (show (v i:ℝ) ≤ w i from h i) (sq_nonneg _))

theorem energy_mean_eq (w : ℕ → ℝ≥0) :
    (∫⁻ z, energy w z ∂standard ℕ) = ∑' i, (w i:ℝ≥0∞) := by
  unfold energy
  rw [lintegral_tsum (fun i => (show Measurable (fun z : Seq =>
    ENNReal.ofReal ((w i:ℝ)*z i^2)) by fun_prop).aemeasurable)]
  apply tsum_congr
  intro i
  have h := normal_affine_mse_eq 0 0 1 1
  simp only [zero_add,sub_zero,one_mul,one_pow,zero_pow (by decide : 2 ≠ 0),
    NNReal.coe_one,ENNReal.ofReal_one] at h
  have he : MeasurePreserving (fun z : Seq => z i) (standard ℕ) (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun _ => gaussianReal 0 1) i
  have ht := he.lintegral_comp (show Measurable (fun z : ℝ => ENNReal.ofReal (z^2)) by fun_prop)
  simp_rw [ENNReal.ofReal_mul (w i).coe_nonneg]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ht,h,mul_one,ENNReal.ofReal_coe_nnreal]

theorem measurePreserving_update_fst (i : ℕ) :
    MeasurePreserving (fun z : Seq × ℝ => Function.update z.1 i z.2)
    ((standard ℕ).prod (gaussianReal 0 1)) (standard ℕ) :=
  measurePreserving_fst.comp
      (TemperedPosterior.measurePreserving_exchange (fun _ => gaussianReal 0 1) i)

theorem energy_eq (w : ℕ → ℝ≥0) (z : Seq) (x : ℝ) :
    energy w (Function.update z 0 x) =
      ENNReal.ofReal ((w 0:ℝ)*x^2) + energy (fun i => w (i+1)) (fun i => z (i+1)) := by
  unfold energy
  rw [tsum_eq_zero_add' (f := fun i => ENNReal.ofReal
    ((w i:ℝ)*(Function.update z 0 x i)^2)) CompleteLattice.summable]
  simp

end NonparametricBayes.AdaptiveCredibleBall
