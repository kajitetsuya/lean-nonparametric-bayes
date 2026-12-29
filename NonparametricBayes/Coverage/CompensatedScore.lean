/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.SignalPenalty
public import NonparametricBayes.Coverage.GapGeometry

/-! # A monotone comparison for the maximizer
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, Theorem 3.6, PDF p. 12. Multiplying the dimension by its exponent produces a derivative of exactly twice the dimension times one minus the log dimension.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
open scoped Topology

def loadDim (n a : ℝ) := degree a 0 * effective a 0 n

theorem hasDerivAt_loadDim {n a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) :
    HasDerivAt (loadDim n) (2*effective a 0 n*(1-log (effective a 0 n))) a := by
  have hd : HasDerivAt (fun t => degree t 0) 2 a := by
    simpa [degree] using! ((((hasDerivAt_id' a).const_mul 2).add_const (2*(0:ℝ))).add_const 1)
  have he := zero_lt_one.trans_le (one_le_degree ha (le_refl (0:ℝ)))
  convert! hd.mul (hasDerivAt_effective hn ha le_rfl) using 1
  rw [← log_effective_eq_log hn ha (le_refl (0:ℝ))]
  field_simp
  ring

def compensated (t z : Seq) (n : ℝ) (J : ℕ) (a : ℝ) :=
  objectiveValue direct n (readings direct t n z) a + (3*n/2)*penalty t n J a +
    tolerance 1/2 * loadDim n a

variable {t z : Seq} {n A a : ℝ} {J : ℕ}

theorem deriv_compensated_pos (hn : 1 ≤ n) (ha : a ∈ Ioc (0:ℝ) A)
    (ht : ∀ i ≥ J, t i = 0) (hz : z ∈ goodScore direct t n 0 1 A)
    (he : 4 ≤ effective A 0 n) :
    0 < deriv (compensated t z n J) a := by
  have hp := ha.1
  have hi := zero_lt_one.trans_le hn
  have hh := he.trans (dimension_anti hp.le le_rfl hn ha.2)
  have hl := effective_le_score direct_mild hn ⟨hp.le,ha.2⟩ hz hh
    (information_prefix_le t ht n a hi)
  have hd := ((hasDerivAt_objectiveValue direct_mild.ne_zero hi hz.1 hp).add
    ((hasDerivAt_penalty t hi J a).const_mul (3*n/2))).add
      ((hasDerivAt_loadDim hi hp.le).const_mul (tolerance 1/2))
  have hu : HasDerivAt (compensated t z n J) _ a := hd
  rw [hu.deriv,show 3*n/2*(2/n*infoSum direct t n a J) =
    3*infoSum direct t n a J by field_simp]
  have hm := log_pos (show 1 < effective a 0 n by linarith)
  unfold tolerance at hl ⊢
  linarith [mul_pos (show 0 < effective a 0 n by linarith) hm]

theorem compensated_strictMonoOn (hn : 1 ≤ n) (ht : ∀ i ≥ J, t i = 0)
    (hz : z ∈ goodScore direct t n 0 1 A) (he : 4 ≤ effective A 0 n) :
    StrictMonoOn (compensated t z n J) (Icc 0 A) := by
  have hi := zero_lt_one.trans_le hn
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · have h₁ : ContinuousOn (penalty t n J) (Icc 0 A) :=
      fun x _ => (hasDerivAt_penalty t hi J x).continuousAt.continuousWithinAt
    have h₂ : ContinuousOn (loadDim n) (Icc 0 A) :=
      fun x hx => (hasDerivAt_loadDim hi hx.1).continuousAt.continuousWithinAt
    exact (((continuousOn_objectiveValue direct_mild.ne_zero hi hz.1).mono Icc_subset_Ici_self).add
      (continuousOn_const.mul h₁)).add (continuousOn_const.mul h₂)
  rw [interior_Icc]
  exact fun _ hx => deriv_compensated_pos hn ⟨hx.1,hx.2.le⟩ ht hz he

end NonparametricBayes.AdaptiveCredibleBall
