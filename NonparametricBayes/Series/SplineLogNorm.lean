/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SplineStability
public import NonparametricBayes.Series.ExponentialKernel
public import NonparametricBayes.Series.CenteredApproximation

/-! # A common log-spline envelope constant
GV (2017), Lemma 9.2, p. 235 and Theorem 9.1, p. 234.
The same positive number controls the inverse comparison
and determines how small the true log density must be.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NonparametricBayes

def splineDualBound (r : ℕ) : ℝ := Classical.choose (exists_cellDualTable r)

theorem splineDualBound_spec (r : ℕ) :
    ∃ g, 1 ≤ splineDualBound r ∧ IsCellDualTable r g (splineDualBound r) :=
  Classical.choose_spec (exists_cellDualTable r)

theorem splineDualBound_pos (r : ℕ) : 0 < splineDualBound r := by
  obtain ⟨_,h,_⟩ := splineDualBound_spec r
  exact zero_lt_one.trans_le h

/-- The bound on the log density for which the spline comparison holds, equal to half the inverse
of the dual bound. -/
def splineLogConstant (r : ℕ) := 1/(2*splineDualBound r)

theorem splineLogConstant_pos (r : ℕ) : 0 < splineLogConstant r :=
  div_pos zero_lt_one (mul_pos zero_lt_two (splineDualBound_pos _))

theorem abs_ofLp_le_two_mul {I : Type*} [Fintype I] [Nonempty I] (u : centeredSpace I)
    {c L : ℝ} (h : ∀ i, |u.val i-c| ≤ L) (i : I) : |u.val i| ≤ 2*L := by
  have he : coefficientMean (fun j => u.val j-c) = -c := by
    rw [coefficientMean,Finset.sum_sub_distrib,show ∑ j, u.val j = 0 from u.property,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,zero_sub,neg_div,
      mul_div_cancel_left₀ _ (by positivity)]
  have ht := coefficientMean_abs_le h
  rw [he,abs_neg] at ht
  calc
    _ = |u.val i-c+c| := by rw [sub_add_cancel]
    _ ≤ 2*L := (abs_add_le _ _).trans ((add_le_add (h i) ht).trans_eq (two_mul _).symm)

theorem splineLogConstant_le {K r : ℕ} [NeZero K] (u : centeredSpace (Fin (K+r)))
    {c L : ℝ} (hl : 0 ≤ L)
    (h : ∀ᵐ x ∂unitBase, |centeredSeries (splineBasis K r) u x-c| ≤ L)
    (i : Fin (K+r)) : splineLogConstant r*|u.val i| ≤ L := by
  have hμ := isProbabilityMeasure_unitBase
  have hn : Nonempty (Fin (K+r)) := ⟨⟨0,Nat.add_pos_left (NeZero.pos K) r⟩⟩
  obtain ⟨g,hc,hg⟩ := splineDualBound_spec r
  have hb := unityBasis_unitBase K r
  have hu : ∀ᵐ x ∂unitBase,
      |basisSeries (splineBasis K r) (fun j => u.val j-c) x| ≤ L := by
    filter_upwards [h,hb.2] with x hx hx'
    simp only [basisSeries,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hx'.2,mul_one]
    exact hx
  have ht := abs_ofLp_le_two_mul u
    ((hg.dualBasis_unitBase K).inverse_le hb (hg.localizedFamily_unitBase (zero_le_one.trans hc) K)
      hl hu) i
  rw [splineLogConstant,one_div,inv_mul_le_iff₀ (by positivity)]
  exact ht.trans_eq (mul_assoc _ _ _).symm

theorem ae_abs_centeredSeries_le_two_mul {K r : ℕ} [NeZero K] {u : centeredSpace (Fin (K+r))}
    {L : ℝ} (hu : u ∈ seriesBox (Fin (K+r)) L) :
    ∀ᵐ x ∂unitBase, |centeredSeries (splineBasis K r) u x -
      logPartition unitBase (centeredSeries (splineBasis K r) u)| ≤ 2*L := by
  have hμ := isProbabilityMeasure_unitBase
  have hb := unityBasis_unitBase K r
  have hl := hb.ae_abs_centeredSeries_le hu
  have hm : Measurable (centeredSeries (splineBasis K r) u) :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_const (a := u.val i)).mul (hb.1 i)
  have hi := Integrable.of_mem_Icc (exp (-L)) (exp L) hm.exp.aemeasurable
    (hl.mono fun _ hx => ⟨exp_le_exp.mpr (abs_le.mp hx).1,exp_le_exp.mpr (abs_le.mp hx).2⟩)
  have he := integral_mono_ae (integrable_const (exp (-L))) hi
    (hl.mono fun _ hx => exp_le_exp.mpr (abs_le.mp hx).1)
  have ht := integral_mono_ae hi (integrable_const (exp L))
    (hl.mono fun _ hx => exp_le_exp.mpr (abs_le.mp hx).2)
  rw [integral_const,probReal_univ,one_smul] at he ht
  have hc : |logPartition unitBase (centeredSeries (splineBasis K r) u)| ≤ L :=
    abs_le.mpr ⟨(le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he,
      (log_le_iff_le_exp ((exp_pos _).trans_le he)).mpr ht⟩
  exact hl.mono fun _ hx => (abs_sub _ _).trans ((add_le_add hx hc).trans_eq (two_mul _).symm)

end NonparametricBayes
