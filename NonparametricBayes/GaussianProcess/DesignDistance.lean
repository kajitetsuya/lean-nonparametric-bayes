/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianTesting
public import NonparametricBayes.Contraction.BandCosts

/-! # Regression distance in standard deviations
GV (2017), equations (8.31)–(8.33), p. 212. Divide empirical
root-mean-square distance by the standard deviation.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger
variable {ι : Type*} [Fintype ι] {v : ℝ≥0}

/-- The root mean square difference of two regression vectors, in units of the noise standard
deviation. -/
def designDistance (m q : ι → ℝ) (v : ℝ≥0) :=
  Real.sqrt (designSum m q / (Fintype.card ι * (v:ℝ)))

theorem designSum_eq_card (m q : ι → ℝ) (hv : v ≠ 0) :
    designSum m q = (Fintype.card ι * (v:ℝ)) * designDistance m q v ^ 2 := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [designSum]
  | inr h =>
    have hh : 0 ≤ designSum m q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [designDistance,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem exists_normal_design_witness (m q : ι → ℝ) (hv : v ≠ 0)
    {r : ℝ} (hd : designDistance m q v ≤ r) :
    let P := normalProduct m (fun _ => v)
    let Q := normalProduct q (fun _ => v)
    ∃ h : FiniteKL P Q, (kl P Q).toReal ≤ Fintype.card ι*r^2 ∧
      centeredLogMoment P Q 2 h ≤ ENNReal.ofReal ((Real.sqrt (Fintype.card ι*r^2))^(2:ℝ)) := by
  intro P Q
  have hp : 0 < (v:ℝ) := by positivity
  obtain ⟨h,hk,hs⟩ := exists_toReal_kl_eq_and_centeredLogMoment_eq m q hv
  have he : ∑ i, (m i-q i)^2 = designSum m q :=
    Finset.sum_congr rfl fun i _ => sub_sq_comm _ _
  rw [he] at hk hs
  have hu := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ designDistance m q v from Real.sqrt_nonneg _) hd 2) (show 0 ≤ Fintype.card ι * (v:ℝ) by positivity)
  rw [← designSum_eq_card m q hv] at hu
  refine ⟨h,hk.trans_le ((div_le_iff₀ (by positivity)).mpr ?_),hs.le.trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  · linarith [show 0 ≤ Fintype.card ι * (v:ℝ) * r^2 by positivity]
  · rw [Real.rpow_two,Real.sq_sqrt (by positivity),div_le_iff₀ hp]
    linarith

theorem testable_normal_design_test {Θ : Type*} (m a : ι → ℝ) (hv : v ≠ 0)
    (q : Θ → ι → ℝ) {A : Set Θ} {K : Θ → Measure (ι → ℝ)}
    (hK : ∀ θ ∈ A, K θ = normalProduct (q θ) (fun _ => v))
    {s : ℝ} (hs : 0 < s) (h : ∀ θ ∈ A, s ≤ designDistance m (q θ) v ∧
      designDistance a (q θ) v ≤ 9/16*s) :
    Testable (normalProduct m (fun _ => v)) K A
      (layerDecay (Fintype.card ι*s^2/12)) (layerDecay (Fintype.card ι*s^2/12)) := by
  have hp : 0 < (v:ℝ) := by positivity
  let D := Fintype.card ι * (v:ℝ) * s^2
  have he : Fintype.card ι*s^2/12 = D/(12*v) := by unfold D; field_simp
  rw [he]
  refine testable_normal_band_test m a hv q hK ?_
  intro θ hθ
  obtain ⟨h1,h2⟩ := h θ hθ
  rw [designSum_eq_card _ _ hv,designSum_eq_card a _ hv]
  have hx : 0 ≤ designDistance a (q θ) v := Real.sqrt_nonneg _
  have hu : designDistance a (q θ) v ^ 2 ≤ s^2/3 := by
    nlinarith [pow_le_pow_left₀ hx h2 2]
  have hn : 0 ≤ Fintype.card ι * (v:ℝ) := by positivity
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le h1 2) hn,
    (mul_le_mul_of_nonneg_left hu hn).trans_eq (mul_div_assoc _ _ _).symm⟩

end NonparametricBayes
