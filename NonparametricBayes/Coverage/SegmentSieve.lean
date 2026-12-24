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

attribute [local instance] openUniform_probability

/-- The coordinates in `[0, 1]` that are not in the exceptional set `E` for the label `j`. -/
def ordinarySieve (E : Set Point) (j : ℕ) :=
  {x : ℝ | x ∈ Icc (0:ℝ) 1 ∧ (j,x) ∉ E}

variable {E : Set Point} {j : ℕ} {n b a : ℝ} {S : Finset ℕ}

theorem sieve_measurable (he : MeasurableSet E) (j : ℕ) :
    MeasurableSet (ordinarySieve E j) :=
  measurableSet_Icc.inter ((measurable_const.prodMk measurable_id) he.compl)

theorem sieve_compl (E : Set Point) (j : ℕ) :
    openUniform (ordinarySieve E j)ᶜ = openUniform {x | (j,x) ∈ E} := by
  apply measure_congr
  filter_upwards [show ∀ᵐ x ∂openUniform, x ∈ Ioo (0:ℝ) 1 from
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  simp [ordinarySieve,hx.1.le,hx.2.le]

theorem hyper_leakage (hj : j < firstOmitted n) :
    openUniform (ordinarySieve (band n) j)ᶜ = 0 := by
  rw [sieve_compl]
  have ht : ∀ x : ℝ, (j,x) ∉ band n := fun _ h => hj.not_ge h.1.1
  simp [ht]

theorem search_leakage (ha : a ≤ 1) (S : Finset ℕ) (j : ℕ) :
    openUniform (ordinarySieve (reveal S a) j)ᶜ ≤ ENNReal.ofReal a := by
  rw [sieve_compl]
  exact (measure_mono (show {x | (j,x) ∈ reveal S a} ⊆ Ioo (1-a) 1 from
    fun _ h => h.2)).trans_eq (short_interval ha)

theorem ordinary_position {x : ℝ} (hx : x ∈ ordinarySieve E j) (n b : ℝ) :
    project E n b (j,x) = stretch n j*x := ite_eq_right hx.2

theorem ordinary_distance (h : origin ∉ E) {x : ℝ} (hx : x ∈ ordinarySieve E j) (n b : ℝ) :
    separation E n b origin (j,x) = |stretch n j*x| := by
  have ht : project E n b origin = 0 := by rw [project,ite_eq_right h];simp [origin]
  rw [separation,ht,ordinary_position hx,zero_sub,abs_neg]

theorem sieve_net (h : origin ∉ E) (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u)
    {A : Set ℝ} (ha : ∀ x ∈ A, x ∈ ordinarySieve E j ∧
      separation E n b origin (j,x) ∈ Icc u (2*u)) :
    ∃ F : Finset ℝ, F.card ≤ 9 ∧ (↑F : Set ℝ) ⊆ A ∧
      StrictNet A (fun x y => separation E n b (j,x) (j,y)) (u/2) F := by
  apply internal_bins hu (fun x => project E n b (j,x)) A
  intro x hx
  obtain ⟨hs,ht⟩ := ha x hx
  have hp := mul_nonneg (zero_le_one.trans (stretch_ge hn j)) hs.1.1
  rw [ordinary_distance h hs,abs_of_nonneg hp] at ht
  rw [ordinary_position hs]
  exact ht

theorem sieve_small (h : origin ∉ E) (hn : 1 ≤ n) (hj : (↑(j+1):ℝ) ≤ n^8)
    {γ : ℝ} (hγ : 0 ≤ γ) (hk : 7+γ ≤ (↑(j+1):ℝ)) (b : ℝ) :
    openUniform {x | x ∈ ordinarySieve E j ∧
      separation E n b origin (j,x) ≤ √((↑(j+1):ℝ)*log n/n)} ≤
      ENNReal.ofReal (exp (-((3+γ)*log n))) :=
  ordinary_small hn hj hγ hk fun _ hx => (ordinary_distance h hx.1 n b).symm.trans_le hx.2

end NonparametricBayes.SieveCoverage
