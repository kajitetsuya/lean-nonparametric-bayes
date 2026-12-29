/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.GreedyResolution

/-! # Error of a piecewise constant fit for an arbitrary sampling law
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1, PDF p. 21, and Appendix A.1, pp. 39–43.
A leaf can be empty on the matched region. For jump functions
the relevant defect is the mass of mismatched routing under the
chosen law, which can charge split faces.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

variable {X L : Type*} {leaf : X → L} {G : Set X} {f : X → ℝ} {D B : ℝ}

def Oscillation (leaf : X → L) (G : Set X) (f : X → ℝ) (D : ℝ) :=
  ∀ x ∈ G, ∀ y ∈ G, leaf x = leaf y → |f x-f y| ≤ D

theorem Oscillation.exists_heights (h : Oscillation leaf G f D) :
    ∃ a : L → ℝ, (∀ x ∈ G, |f x-a (leaf x)| ≤ D) ∧
      ∀ l, a l = 0 ∨ ∃ x ∈ G, leaf x = l ∧ a l = f x := by
  let T (l : L) := {x | x ∈ G ∧ leaf x = l}
  let a (l) := if hh : (T l).Nonempty then f hh.choose else 0
  refine ⟨a,fun x hx => ?_,fun l => ?_⟩
  · have hh : (T (leaf x)).Nonempty := ⟨x,hx,rfl⟩
    rw [show a (leaf x) = _ from dite_eq_left hh]
    exact h x hx _ hh.choose_spec.1 hh.choose_spec.2.symm
  by_cases hh : (T l).Nonempty
  · exact .inr ⟨_,hh.choose_spec.1,hh.choose_spec.2,dite_eq_left hh⟩
  exact .inl (dite_eq_right hh)

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem two_zone_le {g : X → ℝ} (hm : MeasurableSet G) {R v : ℝ}
    (hv : 0 < v) (h₁ : ∀ x ∈ G, |f x-g x| ≤ D)
    (h₂ : ∀ x ∉ G, |f x-g x| ≤ R) :
    (∫⁻ x, ENNReal.ofReal (|f x-g x|^v) ∂μ) ≤
      ENNReal.ofReal (D^v)+ENNReal.ofReal (R^v)*μ Gᶜ := by
  rw [← lintegral_add_compl _ hm]
  have he (S : Set X) (hS : MeasurableSet S) (r : ℝ) (h : ∀ x ∈ S, |f x-g x| ≤ r) :
      (∫⁻ x in S, ENNReal.ofReal (|f x-g x|^v) ∂μ) ≤ ENNReal.ofReal (r^v)*μ S := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hS fun x hx =>
      ENNReal.ofReal_le_ofReal (rpow_le_rpow (abs_nonneg _) (h x hx) hv.le)
  exact add_le_add ((he G hm D h₁).trans ((mul_le_mul' le_rfl prob_le_one).trans_eq
    (mul_one _))) (he Gᶜ hm.compl R h₂)

theorem Oscillation.exists_bounded (h : Oscillation leaf G f D) (hm : MeasurableSet G)
    (hb : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) :
    ∃ a : L → ℝ, (∀ l, |a l| ≤ B) ∧ (∀ x ∈ G, |f x-a (leaf x)| ≤ D) ∧
      ∀ v : ℝ, 0 < v →
      (∫⁻ x, ENNReal.ofReal (|f x-a (leaf x)|^v) ∂μ) ≤
        ENNReal.ofReal (D^v)+ENNReal.ofReal ((2*B)^v)*μ Gᶜ := by
  obtain ⟨a,ha,he⟩ := h.exists_heights
  have hu l : |a l| ≤ B := by
    rcases he l with h|⟨x,_,_,h⟩
    · rw [h,abs_zero];exact hb
    rw [h];exact hf _
  refine ⟨a,hu,ha,fun _ hv => two_zone_le (g := fun x => a (leaf x)) hm hv ha ?_⟩
  intro x _
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x) (hu _))

theorem Oscillation.exists_projected {g : X → ℝ} (h : Oscillation leaf univ g D)
    (hm : MeasurableSet G) (he : ∀ x ∈ G, f x = g x) {R : ℝ}
    (hr : 0 ≤ R) (hf : ∀ x ∉ G, |f x-g x| ≤ R) :
    ∃ a : L → ℝ, (∀ x, |f x-a (leaf x)| ≤ D+R) ∧
      (∀ x ∈ G, |f x-a (leaf x)| ≤ D) ∧ ∀ v : ℝ, 0 < v →
      (∫⁻ x, ENNReal.ofReal (|f x-a (leaf x)|^v) ∂μ) ≤
        ENNReal.ofReal (D^v)+ENNReal.ofReal ((D+R)^v)*μ Gᶜ := by
  obtain ⟨a,ha,_⟩ := h.exists_heights
  have h₁ (x) (hx : x ∈ G) : |f x-a (leaf x)| ≤ D := by
    rw [he x hx];exact ha _ (mem_univ _)
  have h₂ x : |f x-a (leaf x)| ≤ D+R := by
    by_cases hx : x ∈ G
    · exact (h₁ x hx).trans (le_add_of_nonneg_right hr)
    linarith [abs_sub_le (f x) (g x) (a (leaf x)),hf x hx,ha x (mem_univ x)]
  exact ⟨a,h₂,h₁,fun _ hv => two_zone_le (g := fun x => a (leaf x)) hm hv h₁ (fun x _ => h₂ x)⟩

end NonparametricBayes.RegressionTree
