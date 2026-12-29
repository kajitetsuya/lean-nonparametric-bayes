/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SplineBasis
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Reproducing all lower powers from a single degree
GV (2017), Appendix E.2, Lemma E.5, pp. 551–552.
Differentiate in the shift parameter. No differentiability in
the observation is required, even at the knots.
-/
@[expose] public section
open Set
open scoped ContDiff
namespace NonparametricBayes
variable {X : Type*} {I : Type} [Fintype I] {s : Set X} {B : I → X → ℝ} {z : X → ℝ}
    {k r : ℕ}

def ReproducesPower (s : Set X) (B : I → X → ℝ) (z : X → ℝ) (r : ℕ) : Prop :=
  ∃ u : I → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (u i)) ∧
    ∀ x ∈ s, ∀ t : ℝ, (∑ i, u i t*B i x) = (t-z x)^r

/-- The extraction rule depends only on the two degrees. In particular,
changing the shift, knots, or number of coefficients does not change the rule. -/
theorem exists_shift_extraction (hk : k ≤ r) :
    ∃ E : (ℝ → ℝ) → ℝ → ℝ, (∀ g, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (E g)) ∧
      ∀ {J : Type} [Fintype J] (u : J → ℝ → ℝ) (v : J → ℝ) (y : ℝ),
        (∀ i, ContDiff ℝ ∞ (u i)) → (∀ t, (∑ i, u i t*v i) = (t-y)^r) →
        ∀ t, (∑ i, E (u i) t*v i) = (t-y)^k := by
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨id,fun _ h => h,by intro J inst u v y h₁ h₂; exact h₂⟩
  | of_succ j _ ih =>
    obtain ⟨E,hE,h⟩ := ih
    refine ⟨fun g t => deriv (E g) t/(j+1:ℝ),?_,?_⟩
    · intro g hg
      simp only [div_eq_mul_inv]
      exact (contDiff_infty_iff_deriv.mp (hE g hg)).2.mul contDiff_const
    intro J _ u v y hu he t
    have hl : HasDerivAt (fun b => ∑ i, E (u i) b*v i) (∑ i, deriv (E (u i)) t*v i) t :=
      HasDerivAt.fun_sum (A := fun i b => E (u i) b*v i)
        (fun i _ => ((contDiff_infty_iff_deriv.mp (hE _ (hu i))).1 t).hasDerivAt.mul_const _)
    have hr : HasDerivAt (fun b => (b-y)^(j+1)) ((j+1:ℝ)*(t-y)^j) t := by
      simpa using (((hasDerivAt_id' t).sub_const y).fun_pow (j+1))
    rw [show (fun b => ∑ i, E (u i) b*v i) = (fun b => (b-y)^(j+1)) from
      funext (h u v y hu he)] at hl
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div,hl.unique hr,mul_div_cancel_left₀ _ (by positivity)]

theorem ReproducesPower.lower (h : ReproducesPower s B z r) (hk : k ≤ r) :
    ReproducesPower s B z k := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨E,hE,h⟩ := exists_shift_extraction hk
  exact ⟨fun i => E (u i),fun i => hE _ (hu i),fun x hx => h u (fun i => B i x) (z x) hu (he x hx)⟩

theorem reproducesPower_Ico_zero (K r : ℕ) [NeZero K] (hk : k ≤ r) :
    ReproducesPower (Ico (0:ℝ) 1) (splineBasis K r) (fun x => x*K) k := by
  refine ReproducesPower.lower (r := r) ?_ hk
  refine ⟨fun i t => knotProduct K r t i.val,?_,fun x hx t => basisSeries_eq_sub_pow r hx t⟩
  intro i
  have h (j l : ℕ) : ContDiff ℝ ∞ (fun t => knotProduct K l t j) := by
    induction l with
    | zero => simpa [knotProduct] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1:ℝ)))
    | succ l ih =>
      simp_rw [knotProduct_left_eq]
      exact ih.mul (contDiff_id.sub contDiff_const)
  exact h _ _

theorem ReproducesPower.exists_basisSeries_eq_sum (h : ReproducesPower s B z r)
    (a : Fin (r+1) → ℝ) (t : ℝ) :
    ∃ u : I → ℝ, ∀ x ∈ s,
      basisSeries B u x = ∑ k : Fin (r+1), a k*(t-z x)^k.val := by
  have hu (k : Fin (r+1)) := h.lower (Nat.le_of_lt_succ k.isLt)
  unfold ReproducesPower at hu
  choose u _ he using hu
  refine ⟨fun i => ∑ k, a k*u k i t,?_⟩
  intro x hx
  unfold basisSeries
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum,he k x hx t]

end NonparametricBayes
