/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CameronMartin
public import NonparametricBayes.Semiparametric.SequenceCoupling
public import NonparametricBayes.Semiparametric.SequenceFunctional

/-! # The likelihood of a shift in Gaussian white noise
Giordano and Kekkonen, arXiv:1811.04058v4, (2.1)–(2.3), PDF p. 4. The noise is given by its coordinates in an orthonormal basis, which are independent standard normal variables. The coefficient of the linear term in (2.3) must be the inverse square of the noise level for the observation in (2.1), and this file uses the standardized noise.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.InverseProblem
open WhiteNoise

/-- The coordinates of standard white noise. -/
def noise : Measure (ℕ → ℝ) := sequenceLaw (fun _ => 0) (fun _ => 1)

theorem isProbabilityMeasure_noise : IsProbabilityMeasure noise := by unfold noise;infer_instance
attribute [instance] isProbabilityMeasure_noise

/-- The log-likelihood ratio of a standardized shift. -/
def noiseScore (m z : ℕ → ℝ) := linearSeries m z-(∑' i, m i^2)/2

variable {m a : ℕ → ℝ}

theorem noise_series (h : Summable fun i => m i^2) :
    (∀ᵐ z ∂noise, sumsTo (fun i => m i*z i) (linearSeries m z)) ∧
    noise.map (linearSeries m) = gaussianReal 0 (∑' i, m i^2).toNNReal := by
  have hc : compatible m (fun _ => 1) := by simpa [compatible] using h
  obtain ⟨h₁,h₂⟩ := functional_law (m := fun _ => 0) (w := fun _ => 1) (a := 0) hc (by
    unfold sumsTo prefixSum
    simp)
  exact ⟨h₁,h₂.map_eq.trans (by simp [spread])⟩

theorem square_combination (hm : Summable fun i => m i^2) (ha : Summable fun i => a i^2) (t : ℝ) :
    (Summable fun i => m i*a i) ∧ (Summable fun i => (m i+t*a i)^2) ∧
    ∑' i, (m i+t*a i)^2 = ∑' i, m i^2+2*t*∑' i, m i*a i+t^2*∑' i, a i^2 := by
  have h₁ : Summable fun i => m i*a i := by
    refine Summable.of_norm_bounded ((hm.add ha).div_const 2) fun i => ?_
    rw [norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (m i-a i),sq_nonneg (m i+a i)]
  have he : (fun i => (m i+t*a i)^2) = fun i => m i^2+2*t*(m i*a i)+t^2*a i^2 := by
    funext i
    ring
  refine ⟨h₁,by rw [he];exact (hm.add (h₁.mul_left _)).add (ha.mul_left _),?_⟩
  rw [he,(hm.add (h₁.mul_left _)).tsum_add (ha.mul_left _),hm.tsum_add (h₁.mul_left _),tsum_mul_left,
    tsum_mul_left]

/-- The coefficients of a functional of finitely many coordinates. -/
def finiteWeight {I : Finset ℕ} (M : StrongDual ℝ (I → ℝ)) (i : ℕ) : ℝ :=
  if h : i ∈ I then M (Pi.single ⟨i,h⟩ 1) else 0

theorem hasSum_finiteWeight_mul {I : Finset ℕ} (M : StrongDual ℝ (I → ℝ)) (z : ℕ → ℝ) :
    HasSum (fun i => finiteWeight M i*z i) (M (I.restrict z)) := by
  have h : M (I.restrict z) = ∑ i ∈ I, finiteWeight M i*z i := by
    rw [← Finset.sum_attach]
    conv_lhs => rw [← Finset.univ_sum_single (I.restrict z),map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finiteWeight,dite_eq_left i.2,mul_comm,← smul_eq_mul,← map_smul]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
  rw [finiteWeight,dite_eq_right hi,zero_mul]

theorem summable_sq_finiteWeight {I : Finset ℕ} (M : StrongDual ℝ (I → ℝ)) :
    Summable fun i => finiteWeight M i^2 :=
  summable_of_ne_finset_zero (s := I) fun i hi => by rw [finiteWeight,dite_eq_right hi,zero_pow two_ne_zero]

theorem jointScore_noise (h : Summable fun i => m i^2) (I : Finset ℕ) :
    JointScore noise I.restrict (linearSeries m) (I.restrict m) (∑' i, m i^2)
      fun M => ∑' i, finiteWeight M i^2 where
  value := Finset.measurable_restrict I
  score := measurable_linearSeries m
  nonneg M t := by
    have hs := square_combination h (summable_sq_finiteWeight M) t
    have he : M (I.restrict m) = ∑' i, m i*finiteWeight M i := by
      rw [← (hasSum_finiteWeight_mul M m).tsum_eq]
      exact tsum_congr fun i => mul_comm _ _
    rw [he,← hs.2.2]
    exact tsum_nonneg fun i => sq_nonneg _
  law M t := by
    have hs := square_combination h (summable_sq_finiteWeight M) t
    have he : M (I.restrict m) = ∑' i, m i*finiteWeight M i := by
      rw [← (hasSum_finiteWeight_mul M m).tsum_eq]
      exact tsum_congr fun i => mul_comm _ _
    rw [he,← hs.2.2,← (noise_series hs.2.1).2]
    refine Measure.map_congr ?_
    filter_upwards [(noise_series h).1] with z hz
    have hf : sumsTo (fun i => finiteWeight M i*z i) (M (I.restrict z)) :=
      (hasSum_finiteWeight_mul M z).tendsto_sum_nat
    have ht := hz.add (hf.scale t)
    exact (sumsTo.ordered_eq (by convert ht using 2;ring)).symm
  marginal M := by
    rw [← (noise_series (summable_sq_finiteWeight M)).2]
    congr 1
    funext z
    exact (sumsTo.ordered_eq (hasSum_finiteWeight_mul M z).tendsto_sum_nat).symm
  variance _ := tsum_nonneg fun _ => sq_nonneg _

/-- The noise shifted by `m`. -/
theorem map_add_eq_sequenceLaw (m : ℕ → ℝ) : noise.map (fun z => z+m) =
    sequenceLaw m (fun _ => 1) := by
  have h := (measurePreserving_affine m (fun _ : ℕ => (1:ℝ))).map_eq
  have h₁ : squared 1 = 1 := by
    ext
    exact one_pow 2
  rw [h₁] at h
  rw [← h]
  congr 1
  funext z i
  simp [affine,add_comm]

theorem noise_score_measurable (m : ℕ → ℝ) : Measurable (noiseScore m) :=
  (measurable_linearSeries m).sub_const _

/-- The likelihood ratio of a square summable shift is the exponential of the score. -/
theorem withDensity_noise_eq_sequenceLaw (h : Summable fun i => m i^2) :
    noise.withDensity (fun z => ENNReal.ofReal (exp (noiseScore m z))) =
      sequenceLaw m (fun _ => 1) := by
  rw [← map_add_eq_sequenceLaw]
  have hI (I : Finset ℕ) : (noise.withDensity fun z => ENNReal.ofReal (exp (noiseScore m z))).map
      I.restrict = (noise.map fun z => z+m).map I.restrict := by
    rw [Measure.map_map (Finset.measurable_restrict I) (show Measurable fun z : ℕ → ℝ => z+m from
      measurable_id.add_const m)]
    exact (jointScore_noise h I).tilt_law_eq
  have := (jointScore_noise h ∅).isProbabilityMeasure_withDensity_ofReal_exp
  have : IsProbabilityMeasure (noise.withDensity fun z => ENNReal.ofReal (exp (noiseScore m z))) := this
  have := isProbabilityMeasure_map noise (measurable_id.add_const m).aemeasurable
  exact IsProjectiveLimit.unique (P := fun I : Finset ℕ => (noise.map fun z => z+m).map I.restrict)
    hI fun _ => rfl

end NonparametricBayes.InverseProblem
