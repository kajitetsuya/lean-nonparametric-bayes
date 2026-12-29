/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.SymmetricShift

/-! # The decentering cost as an actual infimum
GV (2017), (11.11) and Proposition 11.19, p. 319.
Feasibility uses closed ambient distance. Covariance balls are
closed in the ambient norm before taking the infimum.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Metric
open scoped ENNReal Topology
namespace NonparametricBayes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {w : E} {r A b : ℝ}

def shiftCosts (μ : Measure E) (w : E) (r : ℝ) :=
  {a : ℝ | ∃ b : ℝ, 0 ≤ b ∧ b^2/2 = a ∧ ∃ y ∈ closure (shiftBody μ b), dist w y ≤ r}

def decentering (μ : Measure E) (w : E) (r : ℝ) := sInf (shiftCosts μ w r)

/-- The concentration function at `w`: the decentering cost minus the log centered small-ball
probability. -/
def gaussianConcentration (μ : Measure E) (w : E) (r : ℝ) :=
  decentering μ w r - log (μ.real (ball 0 r))

theorem zero_mem_lowerBounds_shiftCosts (μ : Measure E) (w : E) (r : ℝ) :
    0 ∈ lowerBounds (shiftCosts μ w r) := by
  rintro _ ⟨b,_,rfl,_⟩
  positivity

theorem shiftCosts_nonempty (hw : w ∈ closure (range (covDirection μ))) (hr : 0 < r) :
    (shiftCosts μ w r).Nonempty := by
  obtain ⟨y,⟨L,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp hw r hr
  exact ⟨_,dualSize μ L,dualSize_nonneg _ _,rfl,_,
    subset_closure ⟨L,show dualSize μ L ≤ dualSize μ L from le_rfl,rfl⟩,hy.le⟩

theorem decentering_nonneg (hw : w ∈ closure (range (covDirection μ))) (hr : 0 < r) :
    0 ≤ decentering μ w r :=
  le_csInf (shiftCosts_nonempty hw hr) (zero_mem_lowerBounds_shiftCosts μ w r)

theorem decentering_le_iff (hw : w ∈ closure (range (covDirection μ))) (hr : 0 < r) :
    decentering μ w r ≤ A ↔ PrimalShiftCost μ w r A := by
  have hb : BddBelow (shiftCosts μ w r) := ⟨0,zero_mem_lowerBounds_shiftCosts μ w r⟩
  constructor
  · intro h a ha
    obtain ⟨t,⟨b,hb',he,y,hy,hd⟩,ht⟩ :=
      exists_lt_of_csInf_lt (shiftCosts_nonempty hw hr) (h.trans_lt ha)
    exact ⟨b,hb',he.trans_le ht.le,y,hy,hd⟩
  intro h
  by_contra! hn
  obtain ⟨a,ha,ha'⟩ := exists_between hn
  obtain ⟨b,hb',he,y,hy,hd⟩ := h a ha
  exact ha'.not_ge ((csInf_le hb ⟨b,hb',rfl,y,hy,hd⟩).trans he)

variable [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ]

theorem shiftBody_closure_iff (hc : (∫ x, x ∂μ) = 0) (hb : 0 ≤ b) :
    w ∈ closure (shiftBody μ b) ↔ ∀ L : StrongDual ℝ E, |L w| ≤ b*dualSize μ L := by
  refine ⟨fun hw => shiftBody_dual_le hc hw,?_⟩
  intro h
  by_contra hn
  obtain ⟨r,hr,he⟩ := not_forall.mp (mt Metric.mem_closure_iff.mpr hn) |>.imp
    (fun _ hh => not_imp.mp hh)
  obtain ⟨L,_,hl⟩ := exists_shiftBody_separation hc hb hr (fun y hy =>
    le_of_not_gt fun ht => he ⟨y,hy,ht⟩)
  linarith [(le_abs_self _).trans (h L)]

theorem decentering_le_iff_dualShiftCost (hc : (∫ x, x ∂μ) = 0)
    (hw : w ∈ closure (range (covDirection μ))) (hr : 0 < r) :
    decentering μ w r ≤ A ↔ DualShiftCost μ w r A :=
  (decentering_le_iff hw hr).trans (dualShiftCost_iff hc hw hr).symm

theorem le_shift_slack (hc : (∫ x, x ∂μ) = 0)
    (hw : w ∈ closure (range (covDirection μ))) (hr : 0 < r)
    (ha : decentering μ w r < A) :
    ENNReal.ofReal (exp (-A))*μ (ball 0 r) ≤ μ (ball w (2*r)) := by
  have hp := (decentering_nonneg hw hr).trans_lt ha
  have he : (√(2*A))^2/2 = A := by rw [sq_sqrt (by positivity)];ring
  have hd := (decentering_le_iff_dualShiftCost hc hw hr).mp (le_refl _)
  obtain ⟨L,hL,hl⟩ :=
      hd.exists_dualSize_le_and_dist_covDirection_lt hc hw hr (sqrt_nonneg _) (ha.trans_eq he.symm)
  have hv := pow_le_pow_left₀ (dualSize_nonneg μ L) hL 2
  have hi : ENNReal.ofReal (exp (-A)) ≤ ENNReal.ofReal (exp (-(dualSize μ L^2/2))) :=
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  refine (mul_le_mul' hi le_rfl).trans ((le_shifted_ball hc L r).trans (measure_mono ?_))
  intro x hx
  have hx' := mem_ball.mp hx
  exact mem_ball.mpr (by linarith [dist_triangle x (covDirection μ L) w,dist_comm w (covDirection μ L)])

theorem le_shift (hc : (∫ x, x ∂μ) = 0)
    (hw : w ∈ closure (range (covDirection μ))) (hr : 0 < r) :
    ENNReal.ofReal (exp (-(decentering μ w r)))*μ (ball 0 r) ≤ μ (ball w (2*r)) := by
  let a := decentering μ w r
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (exp (-t))) (𝓝[>] a)
      (𝓝 (ENNReal.ofReal (exp (-a)))) :=
    ENNReal.tendsto_ofReal ((continuous_exp.comp continuous_neg).continuousWithinAt)
  refine le_of_tendsto (ENNReal.Tendsto.mul ht (Or.inr (measure_ne_top _ _))
    tendsto_const_nhds (Or.inr ENNReal.ofReal_ne_top)) ?_
  exact (show ∀ᶠ t : ℝ in 𝓝[>] a, a < t from self_mem_nhdsWithin).mono
    fun _ h => le_shift_slack hc hw hr h

end NonparametricBayes
