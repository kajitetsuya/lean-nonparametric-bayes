/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SplineStability

/-! # From local polynomials to uniform spline approximation
GV (2017), Lemma E.5, pp. 551–552. The approximating
polynomials may have lower degree than the splines, and no
measurable selection of their coefficients is needed.
-/
@[expose] public section
open MeasureTheory Set Real
namespace NonparametricBayes

def PolynomialError (s : Set ℝ) (f : ℝ → ℝ) (m : ℕ) (α A : ℝ) : Prop :=
  ∀ x ∈ s, ∃ a : Fin (m+1) → ℝ, ∀ y ∈ s,
    |f y-∑ k, a k*(x-y)^k.val| ≤ A*|y-x|^α

variable {r m : ℕ} {f : ℝ → ℝ} {α A C : ℝ}

theorem exists_basisSeries_eq_sum (K r : ℕ) [NeZero K] (hm : m ≤ r) (x : ℝ)
    (a : Fin (m+1) → ℝ) :
    ∃ u : Fin (K+r) → ℝ, ∀ y ∈ Ico (0:ℝ) 1,
      basisSeries (splineBasis K r) u y = ∑ k, a k*(x-y)^k.val := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast NeZero.pos K
  have h := reproducesPower_Ico_zero K r hm
  obtain ⟨u,hu⟩ := h.exists_basisSeries_eq_sum (fun k => a k/(K:ℝ)^k.val) (x*K)
  refine ⟨u,fun y hy => (hu y hy).trans (Finset.sum_congr rfl fun k _ => ?_)⟩
  rw [← sub_mul,mul_pow]
  field_simp

theorem PolynomialError.localFit_unitBase (h : PolynomialError (Ico 0 1) f m α A)
    (K : ℕ) [NeZero K] (r : ℕ) (hm : m ≤ r) (ha : 0 < α) (hA : 0 ≤ A)
    (g : (Fin r → Fin (2*r+1)) → ℝ → ℝ) :
    LocalFit unitBase (splineBasis K r) (splineDual K r g) f
      (A*((r+1:ℝ)^2)^α*(Fintype.card (Fin (K+r)) : ℝ)^(-α)) := by
  have hμ : ∀ᵐ x ∂unitBase, x ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  filter_upwards [hμ] with x hx
  obtain ⟨a,he⟩ := h x hx
  obtain ⟨u,hu⟩ := exists_basisSeries_eq_sum K r hm x a
  refine ⟨u,?_,?_⟩
  · rw [hu x hx,sub_self]
    have hx' := he x hx
    rw [sub_self,abs_zero,zero_rpow ha.ne',mul_zero] at hx'
    exact hx'.trans (by positivity)
  intro i hi
  filter_upwards [hμ] with y hy
  intro hj
  rw [hu y hy]
  have hd :=
      knotWindow_diameter_le (splineBasis_window_mem_knotWindow hx hi)
        (splineDual_window_mem_knotWindow hj)
  refine (he y hy).trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow (abs_nonneg _) hd ha.le) hA).trans_eq ?_)
  rw [div_rpow (by positivity) (by positivity),rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv,mul_assoc]

theorem PolynomialError.exists_uniform_splines (h : PolynomialError (Ico 0 1) f m α A)
    (hm : m ≤ r) (ha : 0 < α) (hA : 0 ≤ A) (hf : Measurable f)
    {L : ℝ} (hl : 0 ≤ L) (hb : ∀ x ∈ Ico (0:ℝ) 1, |f x| ≤ L)
    {g : (Fin r → Fin (2*r+1)) → ℝ → ℝ} (hg : IsCellDualTable r g C) (hc : 1 ≤ C)
    (K : ℕ) [NeZero K] :
    ∃ u : Fin (K+r) → ℝ, (∀ i, |u i| ≤ C*L) ∧
      ∀ᵐ x ∂unitBase, |f x-basisSeries (splineBasis K r) u x| ≤
        (1+C)*(A*((r+1:ℝ)^2)^α*(Fintype.card (Fin (K+r)) : ℝ)^(-α)) := by
  have hμ := isProbabilityMeasure_unitBase
  have hb' : ∀ᵐ x ∂unitBase, |f x| ≤ L := (ae_restrict_mem measurableSet_Ico).mono hb
  have ht := hg.localizedFamily_unitBase (zero_le_one.trans hc) K
  refine ⟨dualCoefficient unitBase (splineDual K r g) f,?_,
    (h.localFit_unitBase K r hm ha hA g).ae_abs_sub_basisSeries_le (hg.dualBasis_unitBase K)
      (unityBasis_unitBase K r) ht
      hf hb' (by positivity)⟩
  intro i
  exact ht.abs_dualCoefficient_le i hl (ht.integrable_mul hf hb' i) (hb'.mono fun _ hx _ => hx)

end NonparametricBayes
