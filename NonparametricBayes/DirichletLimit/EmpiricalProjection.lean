/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RadialGaussian
public import NonparametricBayes.DirichletLimit.PerturbMean

/-! # Empirical centering and energy of the bootstrap projection
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. Deterministic data and arbitrary sample spaces.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit

variable {X : Type*} {n : ℕ}

def ones (n : ℕ) : Fin n → ℝ≥0 := fun _ => 1
def varianceRow (x : Fin n → X) (f : X → ℝ) :=
  empirical (fun z => f z ^ 2) x - (empirical f x)^2
def direction (x : Fin n → X) (f : X → ℝ) (t : ℝ) :=
  fun i => t * (f (x i) - empirical f x) / √n

theorem ones_mass_eq (n : ℕ) : mass (ones n) = n := by simp [mass,ones]

theorem empirical_sum (x : Fin n → X) (f : X → ℝ) :
    ∑ i, f (x i) = n * empirical f x := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  unfold empirical
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul]

theorem direction_centered_eq_zero (x : Fin n → X) (f : X → ℝ) (t : ℝ) :
    ∑ i, (ones n i : ℝ) * direction x f t i = 0 := by
  simp only [ones,NNReal.coe_one,one_mul,direction,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,empirical_sum,sub_self,mul_zero,zero_div]

theorem quad_eq (hn : 0 < n) (x : Fin n → X) (f : X → ℝ) (t : ℝ) :
    quad (ones n) (direction x f t) = t^2 * varianceRow x f := by
  have he : ∑ i, (f (x i) - empirical f x)^2 =
      n * varianceRow x f := by
    have h (y : ℝ) : (y-empirical f x)^2 =
        y^2 - 2*empirical f x*y + (empirical f x)^2 := by ring
    simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [empirical_sum x (fun z => f z ^ 2),empirical_sum x f,varianceRow]
    ring
  simp only [quad,ones,NNReal.coe_one,one_mul,direction,div_pow,mul_pow,
    sq_sqrt (Nat.cast_nonneg n),← Finset.sum_div,← Finset.mul_sum,he]
  field_simp

theorem empirical_le {x : Fin n → X} {f : X → ℝ} {M : ℝ}
    (hn : 0 < n) (h : ∀ i, |f (x i)| ≤ M) : |empirical f x| ≤ M := by
  have he := (Finset.abs_sum_le_sum_abs (fun i => f (x i)) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => h i)
  rw [empirical_sum,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem abs_direction_le {x : Fin n → X} {f : X → ℝ} {M T t : ℝ}
    (hn : 0 < n) (h : ∀ i, |f (x i)| ≤ M) (ht : |t| ≤ T) (i : Fin n) :
    |direction x f t i| ≤ 2*T*(M/√n) := by
  rw [direction,abs_div,abs_of_nonneg (sqrt_nonneg _),abs_mul,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  have he := (abs_sub (f (x i)) (empirical f x)).trans (add_le_add (h i) (empirical_le hn h))
  exact (mul_le_mul ht he (abs_nonneg _) ((abs_nonneg t).trans ht)).trans_eq (by ring)

theorem mass_mul_mix_eq_sqrt (hn : 0 < n) (x : Fin n → X) (f : X → ℝ) (t : ℝ)
    {p : Fin n → ℝ} (hp : OnFace (ones n) p) :
    mass (ones n) * mix (direction x f t) p =
      t*√n*(mix (f ∘ x) p - empirical f x) := by
  have hs : (n:ℝ)/√n = √n := by
    rw [div_eq_iff (by positivity : √(n:ℝ) ≠ 0),← sq,sq_sqrt (by positivity)]
  rw [ones_mass_eq]
  simp only [mix,direction,Function.comp_apply,div_mul_eq_mul_div,
    ← Finset.sum_div,mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib,
    hp.1,mul_one]
  rw [← mul_div_assoc,mul_comm (n:ℝ),mul_div_assoc,hs]
  ring

end NonparametricBayes.LaplaceTransform
