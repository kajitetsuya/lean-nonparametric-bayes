/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PathAC
public import NonparametricBayes.PolyaTree.TreeMoments
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Kernel.RadonNikodym

/-! # A density criterion on every finite alphabet
GV (2017), Theorem 3.16, pp. 44–45 and §3.7(v), p. 49.
A summable upper bound on log second-moment inflation along
each branch suffices for a jointly measurable random density.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

/-- The uniform law on infinite paths over the finite alphabet `A`. -/
def uniformPaths (A : Type*) [MeasurableSpace A] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] : Measure (ℕ → A) :=
  Measure.infinitePi (fun _ : ℕ => uniformOn (univ : Set A))

instance isProbabilityMeasure_uniformPaths : IsProbabilityMeasure (uniformPaths A) := by
  unfold uniformPaths;infer_instance

theorem uniformPaths_cell_eq_one (n : ℕ) (x : ℕ → A) :
    (Fintype.card A : ℝ≥0∞)^n * uniformPaths A (pathCell x n) = 1 := by
  have he : pathCell x n = Set.pi (Finset.range n : Set ℕ) (fun i => {x i}) := by
    ext y
    simp [pathCell]
  rw [he,uniformPaths,Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp only [uniformOn_univ,Measure.count_singleton,Finset.prod_const,Finset.card_range,one_div,
    ← mul_pow,ENNReal.mul_inv_cancel (by exact_mod_cast (Fintype.card_ne_zero (α := A)))
      (ENNReal.natCast_ne_top _),one_pow]

theorem dirichletTree_energy_le {a : List A → A → ℝ≥0} (ha : ∀ l, ∃ i, 0 < a l i)
    {b : ℕ → ℝ} (h0 : ∀ n, 0 ≤ b n) (hb : Summable b)
    (h : ∀ l i, (Fintype.card A : ℝ≥0∞)^2 * splitSecond (a l) i ≤
      ENNReal.ofReal (Real.exp (b l.length)))
    (k : ℕ) (x : ℕ → A) :
    (∫⁻ u, ((Fintype.card A : ℝ≥0∞)^k * dirichletTree A u (pathCell x k))^2 ∂treePrior a) ≤
      ENNReal.ofReal (Real.exp (∑' n, b n)) := by
  simp_rw [mul_pow]
  rw [lintegral_const_mul' _ _ (by finiteness),dirichletTree_second_eq ha,
    ← pow_mul, Nat.mul_comm k 2, pow_mul]
  calc
    _ = ∏ i ∈ Finset.range k, (Fintype.card A : ℝ≥0∞)^2 * splitSecond (a (pathNode x i)) (x i) := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range k, ENNReal.ofReal (Real.exp (b i)) :=
      Finset.prod_le_prod fun i _ => by simpa only [length_pathNode_eq] using h (pathNode x i) (x i)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),← Real.exp_sum]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hb.sum_le_tsum _ (fun i _ => h0 i)))

theorem ae_absolutelyContinuous_dirichletTree {a : List A → A → ℝ≥0} (ha : ∀ l, ∃ i, 0 < a l i)
    {b : ℕ → ℝ} (h0 : ∀ n, 0 ≤ b n) (hb : Summable b)
    (h : ∀ l i, (Fintype.card A : ℝ≥0∞)^2 * splitSecond (a l) i ≤
      ENNReal.ofReal (Real.exp (b l.length))) :
    ∀ᵐ u ∂treePrior a, dirichletTree A u ≪ uniformPaths A :=
  ae_absolutelyContinuous_path (dirichletTree A) (fun _ => by finiteness)
    uniformPaths_cell_eq_one ENNReal.ofReal_ne_top (dirichletTree_energy_le ha h0 hb h)

theorem dirichletTree_density {a : List A → A → ℝ≥0} (ha : ∀ l, ∃ i, 0 < a l i)
    {b : ℕ → ℝ} (h0 : ∀ n, 0 ≤ b n) (hb : Summable b)
    (h : ∀ l i, (Fintype.card A : ℝ≥0∞)^2 * splitSecond (a l) i ≤
      ENNReal.ofReal (Real.exp (b l.length))) :
    ∃ p : (List A → A → ℝ) → (ℕ → A) → ℝ≥0∞, Measurable (Function.uncurry p) ∧
      ∀ᵐ u ∂treePrior a, (uniformPaths A).withDensity (p u) = dirichletTree A u := by
  let K := Kernel.const (List A → A → ℝ) (uniformPaths A)
  refine ⟨(dirichletTree A).rnDeriv K,(dirichletTree A).measurable_rnDeriv K,?_⟩
  filter_upwards [ae_absolutelyContinuous_dirichletTree ha h0 hb h] with u hu
  rw [withDensity_congr_ae (show (dirichletTree A).rnDeriv K u =ᵐ[uniformPaths A]
    (dirichletTree A u).rnDeriv (uniformPaths A) from
      Kernel.rnDeriv_eq_rnDeriv_measure (κ := dirichletTree A) (η := K) (a := u)),
    Measure.withDensity_rnDeriv_eq _ _ hu]

end NonparametricBayes
