/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.NormalInformation
public import NonparametricBayes.GaussianProcess.NormalAffinity
public import NonparametricBayes.Contraction.ProductMoments
public import NonparametricBayes.Testing.ProductAffinity

/-! # Independent Gaussian observations at arbitrary designs
GV (2017), Lemma 2.7, pp. 20–21 and Theorem 8.26, p. 212. For
the joint law the KL and centered second moments are sums. Only
their per-observation versions are empirical averages.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger
variable {ι : Type*} [Fintype ι]

/-- The product of normal laws with means `m i` and variances `v i`. -/
noncomputable def normalProduct (m : ι → ℝ) (v : ι → ℝ≥0) :=
  Measure.pi fun i => gaussianReal (m i) (v i)

instance isProbabilityMeasure_normalProduct (m : ι → ℝ) (v : ι → ℝ≥0) :
    IsProbabilityMeasure (normalProduct m v) := by unfold normalProduct; infer_instance

theorem normalVariance_nonneg (m n : ℝ) (v w : ℝ≥0) : 0 ≤ normalVariance m n v w := by
  unfold normalVariance
  positivity

theorem exists_normalProduct_information (m n : ι → ℝ) {v w : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) :
    ∃ h : FiniteKL (normalProduct m v) (normalProduct n w),
      (kl (normalProduct m v) (normalProduct n w)).toReal =
        ∑ i, normalKL (m i) (n i) (v i) (w i) ∧
      centeredLogMoment (normalProduct m v) (normalProduct n w) 2 h =
        ENNReal.ofReal (∑ i, normalVariance (m i) (n i) (v i) (w i)) := by
  choose hf hk hs using fun i => exists_toReal_kl_eq_normalKL (m i) (n i) (hv i) (hw i)
  unfold normalProduct
  refine ⟨finiteKL_pi hf,?_,?_⟩
  · rw [kl_eq_sum,ENNReal.toReal_sum (fun i _ => (hf i).ne)]
    exact Finset.sum_congr rfl fun i _ => hk i
  rw [centeredLogMoment_two_pi hf,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => normalVariance_nonneg _ _ _ _)]
  exact Finset.sum_congr rfl fun i _ => hs i

theorem normalProduct_affinity_eq (m n : ι → ℝ) {v w : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) :
    affinity (normalProduct m v) (normalProduct n w) =
      ∏ i, normalOverlap (m i) (n i) (v i) (w i) := by
  unfold normalProduct
  rw [affinity_pi_eq]
  exact Finset.prod_congr rfl fun i _ => affinity_eq_normalOverlap _ _ (hv i) (hw i)

theorem exists_toReal_kl_eq_and_centeredLogMoment_eq (m n : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    let P := normalProduct m (fun _ => v)
    let Q := normalProduct n (fun _ => v)
    ∃ h : FiniteKL P Q,
      (kl P Q).toReal = (∑ i, (m i-n i)^2)/(2*v) ∧
      centeredLogMoment P Q 2 h = ENNReal.ofReal ((∑ i, (m i-n i)^2)/v) := by
  intro P Q
  have hn := NNReal.coe_ne_zero.mpr hv
  obtain ⟨h,hk,hs⟩ := exists_normalProduct_information m n (v := fun _ => v) (w := fun _ => v)
    (fun _ => hv) (fun _ => hv)
  refine ⟨h,hk.trans ?_,hs.trans (congrArg ENNReal.ofReal ?_)⟩
  · simp [normalKL,div_self hn,Finset.sum_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [normalVariance,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_div,add_zero]
  field_simp

end NonparametricBayes
