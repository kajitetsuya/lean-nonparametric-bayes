/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianCompression

/-! # A uniform starting constant for the rotation argument
GV (2017), Lemma K.12 and Proposition 11.19, p. 319.
The estimate holds for any pair of measurable sets when
half the difference of every two points of the first lies
in the second. The constant is permitted to depend on dimension.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace NonparametricBayes

variable {J : Type*} [Fintype J]

attribute [local instance] isProbabilityMeasure_standardRows isProbabilityMeasure_compressedRows

def compressionRegion (p : J → ℝ) :=
  {y : J → ℝ | rowEnergy y ≤ rowEnergy (fun i => 2*y i+p i)+1}

theorem measurableSet_compressionRegion (p : J → ℝ) : MeasurableSet (compressionRegion p) := by
  unfold compressionRegion rowEnergy
  exact measurableSet_le (by fun_prop) (by fun_prop)

theorem compressionRegion_mem {S : Set (J → ℝ)} {p x : J → ℝ}
    (hp : ∀ y ∈ S, rowEnergy p ≤ rowEnergy y+1) (hx : x ∈ S) :
    compressPoint p x ∈ compressionRegion p := by
  have he : (fun i => 2*compressPoint p x i+p i) = x := by
    funext i
    unfold compressPoint
    ring
  have ht : 2*rowEnergy (compressPoint p x) ≤ rowEnergy x+rowEnergy p := by
    rw [rowEnergy,rowEnergy,rowEnergy,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      unfold compressPoint
      linarith [sq_nonneg (x i+p i)]
  rw [compressionRegion,mem_ofPred_eq,he]
  linarith [hp _ hx]

theorem measure_compressedRows_le (p : J → ℝ) {T : Set (J → ℝ)} (ht : MeasurableSet T) :
    compressedRows p (T ∩ compressionRegion p) ≤
      ENNReal.ofReal (exp (Fintype.card J*log 2+1))*standardRows J T := by
  let μ := standardRows J
  let ν := compressedRows p
  let S := T ∩ compressionRegion p
  let c := ENNReal.ofReal (exp (Fintype.card J*log 2+1))
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_standardRows J
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_compressedRows p
  have hdec : ν.HaveLebesgueDecomposition μ :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ν μ
  have ha := (compressedRows_equivalent p).1
  have hb := (compressedRows_equivalent p).2
  have hd : ∀ᵐ y ∂μ, y ∈ S → ν.rnDeriv μ y ≤ c := by
    filter_upwards [hb.ae_le (llr_compressedRows_ae_eq_card p),exp_llr_of_ac' ν μ hb,
      Measure.rnDeriv_ne_top ν μ] with y hy he hf h
    have hh : llr ν μ y ≤ Fintype.card J*log 2+1 := by
      have hh := h.2
      rw [compressionRegion,mem_ofPred_eq] at hh
      rw [hy]
      linarith
    rw [← ENNReal.ofReal_toReal hf,← he]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hh)
  have hs : MeasurableSet S := ht.inter (measurableSet_compressionRegion _)
  change ν S ≤ c * μ T
  have he : ν S = ∫⁻ y in S, ν.rnDeriv μ y ∂μ := by
    rw [← withDensity_apply _ hs,Measure.withDensity_rnDeriv_eq ν μ ha]
  rw [he]
  refine (lintegral_mono_ae (g := fun _ => c) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae hd] with y hy hh
    exact hh hy
  rw [setLIntegral_const]
  exact mul_le_mul' le_rfl (measure_mono inter_subset_left)

theorem measure_standardRows_le {S T : Set (J → ℝ)} (ht : MeasurableSet T)
    (hc : ∀ x ∈ S, ∀ y ∈ S, compressPoint y x ∈ T) :
    standardRows J S ≤
      ENNReal.ofReal (exp (Fintype.card J*log 2+1))*standardRows J T := by
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,measure_empty]; exact bot_le
  have hb : BddBelow (rowEnergy '' S) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨_,⟨p,hp,rfl⟩,hu⟩ := exists_lt_of_csInf_lt (h.image rowEnergy)
    (lt_add_one (sInf (rowEnergy '' S)))
  have hh (x : J → ℝ) (hx : x ∈ S) : rowEnergy p ≤ rowEnergy x+1 :=
    hu.le.trans (add_le_add (csInf_le hb ⟨x,hx,rfl⟩) le_rfl)
  have he : S ⊆ compressPoint p ⁻¹' (T ∩ compressionRegion p) :=
    fun x hx => ⟨hc x hx p hp,compressionRegion_mem hh hx⟩
  have hw := Measure.le_map_apply (μ := standardRows J) (compressPoint_measurable p).aemeasurable
    (T ∩ compressionRegion p)
  rw [map_compressPoint_eq_compressedRows] at hw
  exact (measure_mono he).trans (hw.trans (measure_compressedRows_le p ht))

end NonparametricBayes
