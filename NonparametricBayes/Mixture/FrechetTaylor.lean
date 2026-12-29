/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.FrechetLine
public import NonparametricBayes.Mixture.GaussianApproximation

/-! # Gaussian approximation from Fréchet derivatives
GV (2017), (9.9)–(9.10), p. 241 and Lemma 9.11, p. 243.
The derivative norm bounds are independent of a coordinate
system. Smoothness β=m+γ includes γ=1.
-/
@[expose] public section
noncomputable section
open MeasureTheory Real Set
open scoped ContDiff
namespace NonparametricBayes
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {p L : X → ℝ}
    {m : ℕ} {γ c : ℝ}

def derivativeSize (p : X → ℝ) (m : ℕ) (j : Fin m) (x : X) :=
  ‖iteratedFDeriv ℝ (j.val+1) p x‖

theorem TopGrowth.taylorGrowth_derivativeSize (h : TopGrowth p L m γ c) (hL : ∀ x, 0 ≤ L x)
    (hc : 0 ≤ c) (hg : 0 ≤ γ) (hp : ContDiff ℝ m p) :
    TaylorGrowth p L m (derivativeSize p m) (m+γ) c := by
  intro x hx
  refine ⟨fun i z => lineJet p x z i.val 0/(i.val.factorial:ℝ),?_,?_,?_,
    fun z t => h.abs_sub_linePolynomial_le_exp hL hc hg hp hx z t⟩
  · intro i
    have he : Continuous (fun z : X => iteratedFDeriv ℝ i.val p x (fun _ => z)) :=
      (iteratedFDeriv ℝ i.val p x).cont.comp (continuous_pi fun _ => continuous_id)
    simp only [lineJet,zero_smul,add_zero]
    exact he.measurable.div_const _
  · intro z
    simp [lineJet]
    rfl
  intro i z
  have hi : (1:ℝ) ≤ ((i.val+1).factorial:ℝ) := by
    exact_mod_cast (show 1 ≤ (i.val+1).factorial from Nat.factorial_pos _)
  simp only [lineJet,zero_smul,add_zero,abs_div,Fin.val_succ,abs_of_nonneg (zero_le_one.trans hi)]
  refine (div_le_self (abs_nonneg _) hi).trans ?_
  simpa only [derivativeSize,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Real.norm_eq_abs] using
      (iteratedFDeriv ℝ (i.val+1) p x).le_opNorm (fun _ => z)

theorem TopGrowth.gaussian_tail {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f G : E → ℝ}
    (h : TopGrowth f G m γ c) (hd : TaylorMoments volume f G m (derivativeSize f m) (m+γ))
    (hp : ContDiff ℝ m f) (hf : IsUnitDensity volume f) (hn : ∀ x, 0 ≤ f x)
    (hg : γ ∈ Ioc (0:ℝ) 1) (hc : 0 < c)
    {a b C τ : ℝ} (hb : 0 < b) (ht : 0 < τ) (hC : 0 ≤ C)
    (hT : ∀ᵐ x ∂(volume : Measure E), a < ‖x‖ → f x ≤ C*exp (-b*‖x‖^τ)) :
    ∃ A : ℝ, 0 < A ∧ SupportedApproximation volume gaussianSmoother f
      (fun s => Metric.closedBall 0 (A*(-log s)^τ⁻¹)) (m+γ) :=
  (h.taylorGrowth_derivativeSize hd.2.1 hc.le hg.1.le hp).gaussian_mixtures_of_tail
    (le_add_of_nonneg_right hg.1.le) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hg.1)
    hc hf hn hd hb ht hC hT

end NonparametricBayes
