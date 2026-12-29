/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.SquareCutoff

/-! # Recover untruncated sampling moments from contractive classes
Ray and van der Vaart, EJS 15 (2021), Theorem 1, p. 2225. All remainders use a common empirical envelope.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LaplaceTransform

open BridgeLimit

variable {X : Type*} {n : ℕ}

theorem empirical_mono {f g : X → ℝ} (x : Fin n → X) (h : ∀ z, f z ≤ g z) :
    empirical f x ≤ empirical g x :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h (x i)) (by positivity)

theorem empirical_sup_le {G : X → ℝ} (x : Fin n → X) (k : ℕ) (i : Fin n) :
    |G (x i)| ≤ √(width k ^ 2 + (n:ℝ)*empirical (excess k ∘ G) x) := by
  have h := Finset.single_le_sum (f := fun j => (excess k ∘ G) (x j))
    (fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  rw [empirical_sum] at h
  have he : G (x i)^2-width k^2 ≤ (n:ℝ)*empirical (excess k ∘ G) x :=
    (le_max_left _ _).trans h
  exact le_sqrt_of_sq_le (by rw [sq_abs];linarith)

variable [MeasurableSpace X] {P : Measure X} {G f : X → ℝ}

theorem square_integrable (hi : Integrable (fun z => G z ^ 2) P) (hf : Measurable f)
    (h : ∀ z, |f z| ≤ G z) : Integrable (fun z => f z ^ 2) P := by
  refine hi.mono' (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h z) 2)

theorem square_error_le (hm : Measurable G) (hi : Integrable (fun z => G z ^ 2) P)
    (hf : Measurable f) (h : ∀ z, |f z| ≤ G z) (x : Fin n → X) (k : ℕ)
    (hk : Integrable (clipped k ∘ f) P) :
    |empirical (fun z => f z^2) x - ∫ z, f z^2 ∂P| ≤
      2*width k*|empirical (clipped k ∘ f) x - ∫ z, clipped k (f z) ∂P| +
      empirical (excess k ∘ G) x + (∫ z, excess k (G z) ∂P) := by
  let r := fun z => f z^2-2*width k*clipped k (f z)
  have h₀ : ∀ z, 0 ≤ r z := fun z => (sq_sub_two_nonneg_and_sq_le_excess k (h z)).1
  have h₁ : ∀ z, r z ≤ (excess k ∘ G) z := fun z => (sq_sub_two_nonneg_and_sq_le_excess k (h z)).2
  have he := empirical_mono x h₁
  have hr : 0 ≤ empirical r x :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => h₀ _)
  have hri : 0 ≤ ∫ z, r z ∂P := integral_nonneg fun z => h₀ z
  have hle := integral_mono ((square_integrable hi hf h).sub (hk.const_mul (2*width k)))
    (excess_integrable hm hi k) h₁
  have hu : empirical r x = empirical (fun z => f z^2) x - 2*width k*empirical (clipped k ∘ f) x := by
    simp only [empirical,r,Function.comp_apply,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  have hv : (∫ z, r z ∂P) = (∫ z, f z^2 ∂P) - 2*width k*(∫ z, clipped k (f z) ∂P) := by
    unfold r
    change Integrable (fun z => clipped k (f z)) P at hk
    rw [integral_sub (square_integrable hi hf h) (hk.const_mul _),integral_const_mul]
  change (∫ z, r z ∂P) ≤ (∫ z, excess k (G z) ∂P) at hle
  rw [hu] at hr he
  rw [hv] at hle hri
  have hw := width_pos k
  have hh := abs_le.mp (le_refl |empirical (clipped k ∘ f) x - ∫ z, clipped k (f z) ∂P|)
  exact abs_le.mpr ⟨by nlinarith [hh.1],by nlinarith [hh.2]⟩

end NonparametricBayes.LaplaceTransform
