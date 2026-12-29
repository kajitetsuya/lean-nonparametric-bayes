/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.WeightedLaw

/-! # Common Gaussian innovations and weighted almost sure membership
GV (2017), Theorem 12.16, p. 385. Countable coordinate sets, zero variances, and anisotropic weights are allowed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

variable {J : Type*}

/-- Independent standard normal variables indexed by `J`. -/
def standard (J : Type*) := sequenceLaw (fun _ : J => 0) (fun _ => 1)

theorem isProbabilityMeasure_standard (J : Type*) : IsProbabilityMeasure (standard J) := by
  unfold standard;infer_instance
attribute [instance] isProbabilityMeasure_standard

def affine (a b : J → ℝ) (x : J → ℝ) (i : J) := a i + b i * x i

def squared (x : ℝ) : ℝ≥0 := ⟨x^2,sq_nonneg x⟩

theorem measurePreserving_affine (a b : J → ℝ) :
    MeasurePreserving (affine a b) (standard J)
      (sequenceLaw a (fun i => squared (b i))) := by
  have he (i : J) : (gaussianReal 0 1).map (fun x => a i+b i*x) =
      gaussianReal (a i) (squared (b i)) := by
    have hm : Measurable (fun x : ℝ => b i*x) := by fun_prop
    rw [show (fun x => a i+b i*x) = (a i + ·) ∘ (b i * ·) from rfl,
      ← Measure.map_map (by fun_prop) hm,gaussianReal_map_const_mul,gaussianReal_map_const_add,
      mul_zero,zero_add,mul_one]
    rfl
  refine ⟨by unfold affine;fun_prop,?_⟩
  unfold standard sequenceLaw affine
  rw [Measure.infinitePi_map_pi _ (f := fun i x => a i+b i*x) (by fun_prop)]
  exact congrArg Measure.infinitePi (funext he)

variable [Countable J]

theorem ae_finiteEnergy_energy (w v : J → ℝ≥0) (hs : Summable fun i => (w i:ℝ)*v i) :
    ∀ᵐ x ∂sequenceLaw (fun _ => 0) v, finiteEnergy w x := by
  let P := sequenceLaw (fun _ => 0) v
  let f := fun (i : J) (x : J → ℝ) => ENNReal.ofReal ((w i:ℝ)*x i^2)
  have hm (i : J) : Measurable (f i) := by unfold f;fun_prop
  have he (i : J) : (∫⁻ x, f i x ∂P) = ENNReal.ofReal ((w i:ℝ)*v i) := by
    have h := normal_affine_mse_eq 0 0 1 (v i)
    simp only [zero_add,sub_zero,one_mul,one_pow,zero_pow (by decide : 2 ≠ 0)] at h
    have ht := (measurePreserving_eval_infinitePi (fun j => gaussianReal 0 (v j)) i).lintegral_comp
      (show Measurable (fun x : ℝ => ENNReal.ofReal (x^2)) by fun_prop)
    unfold f P sequenceLaw
    simp_rw [ENNReal.ofReal_mul (w i).coe_nonneg]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ht,h]
  have hu : (∫⁻ x, ∑' i, f i x ∂P) < ⊤ := by
    rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
    simp_rw [he]
    exact hs.tsum_ofReal_lt_top
  exact (ae_lt_top (Measurable.tsum hm) hu.ne).mono fun _ hx => energy_iff.mpr hx.ne

theorem ae_finiteEnergy_standard (w : J → ℝ≥0) (h : Summable (fun i => (w i:ℝ))) :
    ∀ᵐ x ∂standard J, finiteEnergy w x :=
  ae_finiteEnergy_energy w (fun _ => 1) (by simpa using h)

theorem ae_finiteEnergy_truth {v : J → ℝ≥0} (hv : ∀ i, 0 < v i)
    {w : J → ℝ≥0} (hw : Summable fun i => (w i:ℝ)) :
    ∀ᵐ x ∂sequenceLaw (fun _ => 0) v, finiteEnergy (fun i => w i / v i) x := by
  refine ae_finiteEnergy_energy _ _ ?_
  refine hw.congr fun i => ?_
  rw [NNReal.coe_div,div_mul_cancel₀ _ (show 0 < (v i:ℝ) from hv i).ne']

end NonparametricBayes.WhiteNoise
