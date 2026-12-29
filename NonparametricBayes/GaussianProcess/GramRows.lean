/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SpectralOrder

/-! # Specialization to bounded feature evaluations
Rosa, arXiv:2512.20503v1, Theorems 2 and 3. The squared row bound is needed only
almost everywhere for the actual design distribution.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.EmpiricalGram

open Matrix
attribute [local instance] isProbabilityMeasure_sample

variable {X ι : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {R : ℝ}

def outerRow (u : ι → ℝ) := vecMulVec u u

def population (P : Measure X) (f : X → ι → ℝ) := average P (outerRow ∘ f)

theorem outer_continuous : Continuous (outerRow (ι := ι)) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply i).mul (continuous_apply j)

theorem row_hermitian (u : ι → ℝ) : (outerRow u).IsHermitian := by
  ext i j
  simp [outerRow,vecMulVec_apply,mul_comm]

variable [Fintype ι]

theorem form_eq_sq_dotProduct (u v : ι → ℝ) : form (outerRow u) v = (u ⬝ᵥ v)^2 := by
  rw [form,outerRow,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm v u,sq]
  rfl

theorem row_compact_mem_pi {u : ι → ℝ} (hu : u ⬝ᵥ u ≤ R) :
    u ∈ Set.pi univ (fun _ : ι => Icc (-√R) √R) := by
  intro i _
  have hh : (u i)^2 ≤ R := by
    rw [sq]
    exact (Finset.single_le_sum (f := fun j => u j * u j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hu
  exact abs_le.mp (by simpa only [sqrt_sq_eq_abs] using (sqrt_le_sqrt hh))

variable [DecidableEq ι] {n : ℕ} {f : X → ι → ℝ} {s θ : ℝ}

theorem quadratic_tail_le (hn : 0 < n) (ht : θ ∈ Ioc (0:ℝ) 1)
    (hs : 0 < s) (hr : 0 < R)
    (hf : Measurable f) (hb : ∀ᵐ x ∂P, f x ⬝ᵥ f x ≤ R)
    (hS : (s • (1 : Matrix ι ι ℝ)-population P f).PosSemidef)
    (hj : (Fintype.card ι:ℝ) ≤ exp (exponent n θ s R / 800)) :
    sample P n {x | ∃ v, (n:ℝ)*θ*s/2*(v ⬝ᵥ v) <
      |form (centered (population P f) (outerRow ∘ f) x) v|} ≤
      ENNReal.ofReal (exp (1-exponent n θ s R/800)) := by
  refine gram_le hn ht hs hr (isCompact_univ_pi (fun _ => isCompact_Icc)) hf
    (hb.mono fun _ h => row_compact_mem_pi h) outer_continuous
    (hb.mono fun _ h => ⟨row_hermitian _,posSemidef_vecMulVec_sub_sq_vecMulVec h⟩) hS hj ?_
  refine ae_of_all _ ?_
  rintro x ⟨v,hv⟩ h
  by_contra! he
  obtain ⟨U,hu,_⟩ := exists_resolve h
  exact hv.not_ge (hu.abs_form_le_dotProduct (fun i => (he i).le) v)

end NonparametricBayes.EmpiricalGram
