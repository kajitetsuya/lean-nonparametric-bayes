/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SpectralWitness

/-! # Both supersmooth scale-mixture sieve rates fail
GV (2017), Theorem 11.57(ii), p. 345. In dimension one use
smoothness r = 2 and the same standard normal spectrum with ν
equal to two or three. This gives logarithmic inflations of
order zero and one quarter respectively.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes

theorem tendsto_nearly_parametric_information {w : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n in atTop, a*powerLogRate (1/2) 1 n ≤ w n) :
    Tendsto (fun n : ℕ => n*(w n)^2) atTop atTop := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hl).const_mul_atTop
    (sq_pos_of_pos ha)
  refine tendsto_atTop_mono' atTop ?_ hh
  filter_upwards [h,powerLogRate_pos (1/2) 1,eventually_gt_atTop 0] with n hn hp hi
  have he : (n:ℝ)*((n:ℝ)^(-(1/2:ℝ)))^2 = 1 := by
    rw [← rpow_mul_natCast (Nat.cast_nonneg _),show -(1/2:ℝ)*((2:ℕ):ℝ) = -1 by norm_num,
      rpow_neg_one,mul_inv_cancel₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos ha hp).le hn 2)
    (Nat.cast_nonneg n))
  change a^2*(log n)^2 ≤ n*(a*powerLogRate (1/2) 1 n)^2
  rw [powerLogRate,rpow_one,mul_pow,mul_pow]
  exact le_of_eq (by linear_combination -a^2*(log n)^2*he)

/-- The law of a stationary Gaussian path on `[0, 1]` with an exponentially distributed time
scale. -/
def mixedLaw := ((expMeasure 1).prod featureLaw).map rescaledPath

theorem isProbabilityMeasure_mixedLaw : IsProbabilityMeasure mixedLaw := by
  have := isProbabilityMeasure_featureLaw
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact ⟨by rw [mixedLaw,Measure.map_apply measurable_rescaledPath MeasurableSet.univ];simp⟩

/-- The power of the logarithm in the printed rate: zero for `v ≤ 2` and `1/4` otherwise. -/
def logInflationPower (v : ℝ) : ℝ := if v ≤ 2 then 0 else 1/4

theorem logInflationPower_two_and_three :
    logInflationPower 2 = 0 ∧ logInflationPower 3 = 1/4 := by norm_num [logInflationPower]

/-- Even allowing centers outside the set and closed covering balls,
the entropy and escape requirements are eventually incompatible.
The third requirement concerning the true function is immaterial. -/
theorem stationary_entropy_escape_incompatible {v b B A : ℝ} (hv : 2 ≤ v)
    (hb : 0 < b) (hB : 0 < B) (hc : 0 < A)
    {r w : ℕ → ℝ}
    (hw : ∀ᶠ n in atTop, b*powerLogRate (1/2) 1 n ≤ w n ∧ w n ≤ B*powerLogRate (1/2) 1 n)
    (hr : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ A*w n*(log n)^(logInflationPower v)) :
    (∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, D*exp (-(|x|^v)) ≤ gaussianPDFReal 0 1 x) ∧
    ∀ᶠ n in atTop, ∀ (S : Set C(Icc (0:ℝ) 1,ℝ)), MeasurableSet S →
      ∀ F : Finset C(Icc (0:ℝ) 1,ℝ), (∀ x ∈ S, ∃ y ∈ F, dist y x ≤ r n) →
      (F.card:ℝ) ≤ exp (n*(r n)^2) →
      ENNReal.ofReal (exp (-(4*(n*(w n)^2)))) < mixedLaw Sᶜ := by
  refine ⟨exists_exp_le_gaussianPDFReal_zero hv,?_⟩
  have ht := tendsto_nearly_parametric_information hb (hw.mono fun _ h => h.1)
  have hp : 0 ≤ logInflationPower v ∧ logInflationPower v < 1/2 := by
    unfold logInflationPower
    split <;> norm_num
  have hu := eventually_not_mixedSieve_featureLaw hc hB hp.1 hp.2
    ((hw.and (powerLogRate_pos (1/2) 1)).mono fun n h =>
      ⟨(mul_pos hb h.2).trans_le h.1.1,h.1.2⟩) hr (ht.eventually (eventually_ge_atTop 8))
  filter_upwards [hu] with n hn
  intro S hs F hF he
  rw [mixedLaw,Measure.map_apply measurable_rescaledPath hs.compl,preimage_compl]
  exact lt_of_not_ge fun h => hn ⟨S,F,measurable_rescaledPath hs,hF,he,h⟩

end NonparametricBayes
