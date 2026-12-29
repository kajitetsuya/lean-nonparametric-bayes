/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SpectralApproximation

/-! # Polynomial moment control of nonuniform response variances
Rosa, arXiv:2512.20503v1, Theorem 1, Assumption 4. A single sufficiently high marginal
moment suffices in the strict interior. The truncation is made
before taking the conditional second moment.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RidgeRegression

theorem power_truncation_le {B : ℝ} (hb : 0 < B) (x : ℝ) (k : ℕ) :
    x^2 ≤ B + x^(2*(k+1))/B^k := by
  rw [pow_mul,pow_succ]
  rcases le_total (x^2) B with h|h
  · exact h.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg
      (pow_nonneg (sq_nonneg x) k) (sq_nonneg _)) (by positivity)))
  refine le_trans ?_ (le_add_of_nonneg_left hb.le)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le h k) (sq_nonneg x)

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {κ : Kernel X ℝ} [IsMarkovKernel κ] {k : ℕ} {B : ℝ}

def second (κ : Kernel X ℝ) (x : X) := ∫ y, y^2 ∂κ x
def excess (κ : Kernel X ℝ) (B : ℝ) (k : ℕ) (x : X) := (∫ y, y^(2*(k+1)) ∂κ x)/B^k

theorem excess_nonneg (κ : Kernel X ℝ) (hb : 0 < B) (k : ℕ) (x : X) :
    0 ≤ excess κ B k x := by
  refine div_nonneg (integral_nonneg fun y => ?_) (by positivity)
  rw [pow_mul];positivity

theorem noise_split (hb : 0 < B)
    (hi : Integrable (fun z => z.2^(2*(k+1))) (P ⊗ₘ κ)) :
    (∀ᵐ x ∂P, second κ x ≤ B+excess κ B k x) ∧
    Integrable (excess κ B k) P ∧
    (∫ x, excess κ B k x ∂P) = (∫ z, z.2^(2*(k+1)) ∂(P ⊗ₘ κ))/B^k := by
  have he := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  refine ⟨?_,?_,?_⟩
  · filter_upwards [he.1] with x hx
    have hu : Integrable (fun y => y^(2*(k+1))) (κ x) := hx
    have hh := (integrable_const (μ := κ x) B).add (hu.div_const (B^k))
    have h₂ : Integrable (fun y => y^2) (κ x) := by
      refine hh.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact power_truncation_le hb y k
    have he := integral_mono h₂ hh (fun y => power_truncation_le hb y k)
    simp only [Pi.add_apply] at he
    rw [integral_add (integrable_const B) (hu.div_const (B^k)),
      integral_const,probReal_univ,one_smul,integral_div] at he
    exact he
  · have ht : Integrable (fun x => ∫ y, y^(2*(k+1)) ∂κ x) P := by
      have hh (y : ℝ) : ‖y^(2*(k+1))‖ = y^(2*(k+1)) :=
        Real.norm_of_nonneg (by rw [pow_mul];positivity)
      simpa only [hh] using he.2
    exact ht.div_const _
  unfold excess
  rw [integral_div,Measure.integral_compProd hi]

theorem exists_enough_moments_le {p β : ℝ} (hp : β+p < 1) :
    ∃ k : ℕ, β ≤ (1-β-p)*k := by
  have hd : 0 < 1-β-p := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (β/(1-β-p))
  exact ⟨k,by linarith [(div_lt_iff₀ hd).mp hk]⟩

theorem integral_excess_le_rpow {N p β L : ℝ} (hn : 1 ≤ N)
    (hk : β ≤ (1-β-p)*k) (hL : 0 ≤ L)
    (hi : Integrable (fun z => z.2^(2*(k+1))) (P ⊗ₘ κ))
    (h : (∫ z, z.2^(2*(k+1)) ∂(P ⊗ₘ κ)) ≤ L) :
    (∫ x, excess κ (N^(1-β-p)) k x ∂P) ≤ L*N^(-β) := by
  have hu := zero_lt_one.trans_le hn
  rw [(noise_split (by positivity : 0 < N^(1-β-p)) hi).2.2,← rpow_mul_natCast hu.le,
    div_eq_mul_inv,← rpow_neg hu.le]
  exact mul_le_mul h (rpow_le_rpow_of_exponent_le hn (neg_le_neg hk)) (by positivity) hL

end NonparametricBayes.RidgeRegression
