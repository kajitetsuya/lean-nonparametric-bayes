/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.GeometricKernel
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The one-sided derivative of a common-support geometric mean
GV (2017), Lemma B.5, pp. 520–521. Subtract the secant slope from the
chord to get a nonnegative kernel suitable for Fatou's lemma.
-/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace NonparametricBayes

/-- The negative of the restricted log likelihood kernel of q against p. -/
def endpointKernel (p q : ℝ) :=
  if 0 < p ∧ 0 < q then q * (log p - log q) else 0

theorem hasDerivAt_geometricKernel (p q : ℝ) :
    HasDerivAt (geometricKernel p q) (endpointKernel p q) 0 := by
  unfold geometricKernel
  by_cases h : 0 < p ∧ 0 < q
  · have he := ((((hasDerivAt_id' (0:ℝ)).mul_const (log p)).add
      (((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const (log q))).exp)
    simpa [endpointKernel,h,Real.exp_log h.2,sub_eq_add_neg] using he
  simpa [endpointKernel,h] using hasDerivAt_const (0:ℝ) (0:ℝ)

def chordGap (f : ℝ → ℝ) (t : ℝ) := f 1 - f 0 - slope f 0 t

theorem chordGap_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 0 ≤ chordGap f t := by
  have h := hf.2 (mem_univ 1) (mem_univ 0)
    ht.1.le (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul,mul_one,mul_zero,add_zero] at h
  rw [chordGap,slope_def_field,sub_zero,sub_nonneg,div_le_iff₀ ht.1]
  linarith

theorem chordGap_le {f : ℝ → ℝ} {d t : ℝ} (hf : ConvexOn ℝ univ f)
    (hd : HasDerivAt f d 0) (ht : 0 < t) : chordGap f t ≤ f 1 - f 0 - d :=
  sub_le_sub_left (hf.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) ht hd) _

theorem chordGap_tendsto {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0) :
    Tendsto (chordGap f) (𝓝[>] 0) (𝓝 (f 1 - f 0 - d)) :=
  tendsto_const_nhds.sub (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2

end NonparametricBayes
