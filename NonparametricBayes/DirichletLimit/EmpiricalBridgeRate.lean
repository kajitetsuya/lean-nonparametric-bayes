/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.KieferRates
public import NonparametricBayes.DirichletLimit.StrongScales
public import NonparametricBayes.DirichletLimit.RareEvents

/-! # An almost sure error bound shared by every data vector
GV (2017), Theorem 12.5, pp. 366–367, Summable tails at twice the logarithm suffice. The upper rate is explicit.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped Topology
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {K : UnitTime × ℝ≥0 → Ω → ℝ} {F : Generator Ω}
    {α : Measure ℝ} [IsFiniteMeasure α]

def rateConstant (a : ℝ) := ((baseCost+logCost)*a + (baseCost+logCost+49416))*2

theorem rateConstant_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ rateConstant a := by
  have hb := baseCost_pos
  have hl := logCost_pos
  unfold rateConstant
  positivity

theorem ae_eventually_deviation_le_rateConstant (h : Approximates α P K F) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ,
      deviation K F x ω ≤ rateConstant (α.real univ)*strongRate n := by
  let A := fun n : ℕ => {ω | ∃ x : Fin n → ℝ, rateConstant (α.real univ)*strongRate n ≤
      deviation K F x ω}
  have hf : ∀ᶠ n : ℕ in atTop, P (A n) ≤ ENNReal.ofReal (2*((n:ℝ)^2)⁻¹) := by
    filter_upwards [eventually_ge_atTop 2,loglog_tendsto.eventually (eventually_ge_atTop 1),
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop 1)] with n hn h₂ h₁
    have hh : 1 ≤ log n := h₁
    have hy := h.first_tail_le hn (show 0 < 49416*log n by linarith)
    rw [show -singleRate*(49416*log n) = -2*log n by unfold singleRate;ring,
      exp_log_neg_two (by omega : 0 < n)] at hy
    refine (measure_mono ?_).trans hy
    rintro ω ⟨x,hx⟩
    refine ⟨x,le_trans ?_ hx⟩
    have h₀ := baseCost_pos
    have hl := logCost_pos
    rw [show (baseCost+logCost)*(log n+α.real univ) + 49416*log n =
        (baseCost+logCost)*α.real univ+(baseCost+logCost+49416)*log n by ring]
    exact overhead_le (by positivity) (by positivity) hn hh h₂
  filter_upwards [ae_eventually_notMem_of_rare_outside hf] with ω hω
  filter_upwards [hω] with n hn
  exact fun x => le_of_not_gt fun hx => hn ⟨x,hx.le⟩

omit [MeasurableSpace Ω] in
theorem abs_le_deviation (K : UnitTime × ℝ≥0 → Ω → ℝ) (F : Generator Ω) {n : ℕ}
    (x : Fin n → ℝ) (ω : Ω) (t : ℝ) :
    |√(n:ℝ)*(cdf (F n x ω) t - (empiricalCdf x t:ℝ)) -
      bridge K n (empiricalCdf x t) ω| ≤ deviation K F x ω := by
  have hb : BddAbove (Set.range fun k : Rank n => |slice K n ω k|) :=
    (finite_range _).bddAbove
  obtain ⟨B,hB⟩ := hb
  apply le_ciSup _ t
  refine ⟨√(n:ℝ)*1+(√(n:ℝ))⁻¹*B,?_⟩
  rintro _ ⟨s,rfl⟩
  have hg : |cdf (F n x ω) s - (empiricalCdf x s:ℝ)| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ (empiricalCdf x s).property.1).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans (empiricalCdf x s).property.2⟩
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hg (sqrt_nonneg _)
  rw [bridge,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (√(n:ℝ))⁻¹)]
  exact mul_le_mul_of_nonneg_left (hB (mem_range_self (rankAt x s))) (by positivity)

end NonparametricBayes.KieferCoupling
