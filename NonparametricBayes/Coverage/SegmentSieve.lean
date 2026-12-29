/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SearchFailure

/-! # A common sieve for the two segment experiments
Rousseau and Szabó, arXiv:1609.05067v4, A2–A3, PDF pp. 8–9. The coordinate is nonnegative on each sieve. Its support includes both endpoints, so the reference parameter is in every model.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SieveCoverage

attribute [local instance] isProbabilityMeasure_openUniform

/-- The coordinates in `[0, 1]` that are not in the exceptional set `E` for the label `j`. -/
def ordinarySieve (E : Set Point) (j : ℕ) :=
  {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ (j,x) ∉ E}

variable {E : Set Point} {j : ℕ} {n b a : ℝ} {S : Finset ℕ}

theorem measurableSet_ordinarySieve (he : MeasurableSet E) (j : ℕ) :
    MeasurableSet (ordinarySieve E j) :=
  measurableSet_Icc.inter ((measurable_const.prodMk measurable_id) he.compl)

theorem sieve_compl_eq (E : Set Point) (j : ℕ) :
    openUniform (ordinarySieve E j)ᶜ = openUniform {x | (j,x) ∈ E} := by
  apply measure_congr
  filter_upwards [show ∀ᵐ x ∂openUniform, x ∈ Ioo (0:ℝ) 1 from
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  simp [ordinarySieve,hx.1.le,hx.2.le]

theorem measure_openUniform_eq_zero (hj : j < firstOmitted n) :
    openUniform (ordinarySieve (band n) j)ᶜ = 0 := by
  rw [sieve_compl_eq]
  have ht : ∀ x : ℝ, (j,x) ∉ band n := fun _ h => hj.not_ge h.1.1
  simp [ht]

theorem search_leakage_le (ha : a ≤ 1) (S : Finset ℕ) (j : ℕ) :
    openUniform (ordinarySieve (reveal S a) j)ᶜ ≤ ENNReal.ofReal a := by
  rw [sieve_compl_eq]
  exact (measure_mono (show {x | (j,x) ∈ reveal S a} ⊆ Ioo (1-a) 1 from
    fun _ h => h.2)).trans_eq (measure_openUniform_Ioo_eq ha)

theorem project_eq_stretch_mul {x : ℝ} (hx : x ∈ ordinarySieve E j) (n b : ℝ) :
    project E n b (j,x) = stretch n j*x := ite_eq_right hx.2

theorem separation_eq (h : origin ∉ E) {x : ℝ} (hx : x ∈ ordinarySieve E j) (n b : ℝ) :
    separation E n b origin (j,x) = |stretch n j*x| := by
  have ht : project E n b origin = 0 := by rw [project,ite_eq_right h];simp [origin]
  rw [separation,ht,project_eq_stretch_mul hx,zero_sub,abs_neg]

theorem exists_sieve_net (h : origin ∉ E) (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u)
    {A : Set ℝ} (ha : ∀ x ∈ A, x ∈ ordinarySieve E j ∧
      separation E n b origin (j,x) ∈ Icc u (2*u)) :
    ∃ F : Finset ℝ, F.card ≤ 9 ∧ (↑F : Set ℝ) ⊆ A ∧
      StrictNet A (fun x y => separation E n b (j,x) (j,y)) (u/2) F := by
  apply exists_internal_bins hu (fun x => project E n b (j,x)) A
  intro x hx
  obtain ⟨hs,ht⟩ := ha x hx
  have hp := mul_nonneg (zero_le_one.trans (stretch_ge hn j)) hs.1.1
  rw [separation_eq h hs,abs_of_nonneg hp] at ht
  rw [project_eq_stretch_mul hs]
  exact ht

theorem sieve_le (h : origin ∉ E) (hn : 1 ≤ n) (hj : (↑(j+1):ℝ) ≤ n^8)
    {γ : ℝ} (hγ : 0 ≤ γ) (hk : 7+γ ≤ (↑(j+1):ℝ)) (b : ℝ) :
    openUniform {x | x ∈ ordinarySieve E j ∧
      separation E n b origin (j,x) ≤ √((↑(j+1):ℝ)*log n/n)} ≤
      ENNReal.ofReal (exp (-((3+γ)*log n))) :=
  measure_openUniform_le_ofReal_exp_neg hn hj hγ hk fun _ hx =>
      (separation_eq h hx.1 n b).symm.trans_le hx.2

end NonparametricBayes.SieveCoverage
