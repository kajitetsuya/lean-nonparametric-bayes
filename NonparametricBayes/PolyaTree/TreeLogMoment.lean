/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.TreeReciprocal

/-! # Law-level KL support and second log moments of Dirichlet trees
GV (2017), Theorem 7.1, pp. 165–166, both assertions.
The prior on measures is the pushforward of the independent
split vectors. Null sets may depend on the target law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes
open Hellinger

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Measure (ℕ → A)} [IsProbabilityMeasure P] {r : ℕ → ℝ≥0}

/-- The probability measure on paths determined by an array of splits. -/
def treeLawMap (A : Type*) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (u : List A → A → ℝ) : ProbabilityMeasure (ℕ → A) := ⟨dirichletTree A u,inferInstance⟩

theorem measurable_treeLawMap : Measurable (treeLawMap A) :=
  measurable_randomMeasure_of_kernel (dirichletTree A)

theorem ae_lintegral_rnDeriv_dirichletTree_ne_top (hr : ∀ i, 0 < r i)
    (hs : Summable (fun i => (r i:ℝ)⁻¹))
    (hp : P ≪ uniformPaths A) :
    ∀ᵐ u ∂symmetricTreePrior A r,
      (∫⁻ x, (dirichletTree A u).rnDeriv (uniformPaths A) x ∂P) ≠ ∞ := by
  let K := dirichletTree A
  let f := fun (n : ℕ) u x => pathScale A n * K u (pathCell x n)
  have hm (n) : Measurable (Function.uncurry (f n)) :=
    measurable_const.mul (measurable_cell_mass K n)
  have he (n) : (∫⁻ u, ∫⁻ x, f n u x ∂P ∂symmetricTreePrior A r) ≤ 1 := by
    rw [lintegral_lintegral_swap (hm n).aemeasurable]
    refine (lintegral_mono (g := fun _ => 1) ?_).trans (by simp)
    exact fun x => (lintegral_symmetricTreePrior_eq_one hr n x).le
  let ν := symmetricTreePrior A r
  have hv : (∫⁻ u, atTop.liminf (fun n => ∫⁻ x, f n u x ∂P) ∂ν) ≤ 1 :=
    (lintegral_liminf_le (fun n => (hm n).lintegral_prod_right)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall he))
  have hh := ae_lt_top (Measurable.liminf (fun n => (hm n).lintegral_prod_right))
    (ne_top_of_le_ne_top ENNReal.one_ne_top hv)
  filter_upwards [hh,ae_absolutelyContinuous_symmetricTree A hr hs] with u hu hk
  have hF (n) : Measurable (f n u) := (hm n).comp measurable_prodMk_left
  apply ne_top_of_le_ne_top hu.ne
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hF)
  filter_upwards [hp.ae_le (tendsto_path_density hk (c := pathScale A)
    (fun n => (pathScale_mem_Ioo_zero A n).2.ne) uniformPaths_cell_eq_one)] with x hx
  exact hx.liminf_eq.ge

theorem ae_symmetricTree_logMoment_ne_top (hr : ∀ i, 0 < r i) (hs : Summable (fun i => (r i:ℝ)⁻¹))
    (hp : logMoment P (uniformPaths A) 2 ≠ ∞) :
    ∀ᵐ u ∂symmetricTreePrior A r, logMoment P (dirichletTree A u) 2 ≠ ∞ := by
  have ha : P ≪ uniformPaths A := by
    by_contra hn
    simp [logMoment,hn] at hp
  filter_upwards
      [ae_absolutelyContinuous_symmetricTree A hr hs,
        ae_lintegral_rnDeriv_dirichletTree_ne_top hr hs ha,ae_lintegral_inv_rnDeriv_ne_top hr hs ha]
    with u hu hi hj using logMoment_ne_top_of_reciprocal hp hu hi hj

theorem symmetricTree_law_support (hr : ∀ i, 0 < r i) (hs : Summable (fun i => (r i:ℝ)⁻¹))
    (hp : FiniteKL P (uniformPaths A)) :
    HasKLSupport P (fun q : ProbabilityMeasure (ℕ → A) => (q : Measure (ℕ → A)))
      ((symmetricTreePrior A r).map (treeLawMap A)) :=
  HasKLSupport.pushforward (Q := treeLawMap A)
    (symmetricTree_kl_support hr hs hp) measurable_treeLawMap

end NonparametricBayes
