/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SequenceRisk
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # The weighted sequence topology via a diagonal isometry
GV (2017), Theorem 12.16, p. 385. The nonnegative-weight formulation allows a seminorm on the raw sequences. Strict positivity gives a genuine norm on the finite-energy subspace.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {J : Type*}

/-- The space of square-summable sequences indexed by `J`. -/
abbrev Space (J : Type*) := lp (fun _ : J => ℝ) 2

def scaled (w : J → ℝ≥0) (x : J → ℝ) (i : J) := √(w i:ℝ)*x i
/-- The sequence `x` has a finite `w`-weighted sum of squares. -/
def finiteEnergy (w : J → ℝ≥0) (x : J → ℝ) := Summable (fun i => (w i:ℝ)*x i^2)

theorem memℓp_scaled_iff_finiteEnergy {w : J → ℝ≥0} {x : J → ℝ} :
    Memℓp (scaled w x) 2 ↔ finiteEnergy w x := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  simp only [Real.norm_eq_abs,ENNReal.toReal_ofNat,Real.rpow_two,sq_abs,
    scaled,mul_pow,sq_sqrt (NNReal.coe_nonneg _),finiteEnergy]

def encode (w : J → ℝ≥0) (x : J → ℝ) : Space J :=
  if h : finiteEnergy w x then ⟨scaled w x,memℓp_scaled_iff_finiteEnergy.mpr h⟩ else 0

theorem encode_apply {w : J → ℝ≥0} {x : J → ℝ} (h : finiteEnergy w x) (i : J) :
    encode w x i = √(w i:ℝ)*x i := by rw [encode,dite_eq_left h];rfl

theorem encode_injOn {w : J → ℝ≥0} (hw : ∀ i, 0 < w i) :
    Set.InjOn (encode w) {x | finiteEnergy w x} := by
  intro x hx y hy he
  funext i
  have h := congrArg (fun z : Space J => z i) he
  change encode w x i = encode w y i at h
  rw [encode_apply hx,encode_apply hy] at h
  exact mul_left_cancel₀ (sqrt_pos.mpr (show 0 < (w i:ℝ) from hw i)).ne' h

theorem norm_sq (z : Space J) : ‖z‖^2 = ∑' i, z i^2 := by
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofNat,Real.rpow_two,sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) z

theorem distance_sq {w : J → ℝ≥0} {x y : J → ℝ} (hx : finiteEnergy w x)
    (hy : finiteEnergy w y) :
    dist (encode w x) (encode w y)^2 = ∑' i, (w i:ℝ)*(x i-y i)^2 := by
  rw [dist_eq_norm,norm_sq]
  apply tsum_congr
  intro i
  simp only [FunLike.coe_sub,Pi.sub_apply,encode_apply hx,encode_apply hy,← mul_sub,mul_pow,
    sq_sqrt (NNReal.coe_nonneg _)]

theorem energy_iff {w : J → ℝ≥0} {x : J → ℝ} :
    finiteEnergy w x ↔ (∑' i, ENNReal.ofReal ((w i:ℝ)*x i^2)) ≠ ⊤ := by
  refine ⟨fun h => h.tsum_ofReal_ne_top,fun h => ?_⟩
  have he := ENNReal.summable_toReal h
  simpa only [finiteEnergy, ENNReal.toReal_ofReal (mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))] using he

theorem measurableSet_setOf_finiteEnergy [Countable J] (w : J → ℝ≥0) :
    MeasurableSet {x | finiteEnergy w x} := by
  simp only [energy_iff]
  exact (Measurable.tsum (fun i => by fun_prop) (measurableSet_singleton ⊤)).compl

def decode (w : J → ℝ≥0) (z : Space J) (i : J) := z i / √(w i:ℝ)

theorem scaled_eq {w : J → ℝ≥0} (hw : ∀ i, 0 < w i) (z : Space J) :
    scaled w (decode w z) = z := by
  funext i
  exact mul_div_cancel₀ _ (sqrt_pos.mpr (show 0 < (w i:ℝ) from hw i)).ne'

theorem finiteEnergy_decode {w : J → ℝ≥0} (hw : ∀ i, 0 < w i) (z : Space J) :
    finiteEnergy w (decode w z) := by
  rw [← memℓp_scaled_iff_finiteEnergy,scaled_eq hw]
  exact lp.memℓp z

theorem encode_eq {w : J → ℝ≥0} (hw : ∀ i, 0 < w i) (z : Space J) :
    encode w (decode w z) = z := by
  apply lp.ext
  rw [encode,dite_eq_left (finiteEnergy_decode hw z)]
  exact scaled_eq hw z

theorem decode_eq {w : J → ℝ≥0} (hw : ∀ i, 0 < w i) {x : J → ℝ}
    (hx : finiteEnergy w x) : decode w (encode w x) = x :=
  encode_injOn hw (finiteEnergy_decode hw _) hx (encode_eq hw _)

end NonparametricBayes.WhiteNoise
