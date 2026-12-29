/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CdfTailSum
public import NonparametricBayes.PolyaTree.RampBias

/-! # Approximation of the centered CDF by the empirical ramp
Castillo (2017), Theorem 2, p. 2079. Both the high and low
frequency costs are deterministic and vanish with the depth.
The grid parameter may differ from the actual prior parameter.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped unitInterval NNReal Topology
namespace NonparametricBayes

def correctionFactor (C A H : ℝ) := 4*H*A+2*C*A^2

def cdfApproxCost (b d e c C A H : ℝ) (k : ℕ) :=
  cdfTailCost b d e c C H k + correctionFactor C A H * polyTail (correctionRate b d) 3 k

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    {a : ℕ → ℝ≥0} {n k : ℕ} {b d e c C H A : ℝ}

theorem tendsto_cdfApproxCost (hd : d ∈ Ioo (0:ℝ) 1) (hbd : b < √2*d) (e c C A H : ℝ) :
    Tendsto (cdfApproxCost b d e c C A H) atTop (𝓝 0) := by
  have ht : Tendsto (cdfTailCost b d e c C H) atTop (𝓝 0) := tendsto_levelTail _
  unfold cdfApproxCost
  simpa only [mul_zero,add_zero] using ht.add
    ((tendsto_polyTail (correctionRate_mem hd hbd) 3).const_mul (correctionFactor C A H))

theorem CenteredSplits.sqrt_le_cdfApproxCost {y : TreeData n}
    (hu : CenteredSplits P a n H (posteriorSplit a y))
    (h : ProcessRegular P a b e c C) (ha : ShapeCeiling a d A)
    (hb : b ∈ Ioo (0:ℝ) 1) (he : e ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hbd : b < √2*d) (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hh : 0 < H) (hn : 0 < n) (hk : ScaleBracket d n k) {x : I} {v : ℝ}
    (hv : Tendsto (fun j => levelIntegral (binaryMass (meanPosteriorLaw a y)) j x)
      atTop (𝓝 v)) :
    √(n:ℝ)*|v-empiricalRamp y (k+1) x| ≤ cdfApproxCost b d e c C A H k := by
  let M := correctionFactor C A H
  have hm : 0 ≤ M := by unfold M correctionFactor; positivity
  have hq := h.positive_shape hc
  have hl := hu.abs_countCorrection_le h ha hd.1 hA hb.1 hc hC hh
  have hi := abs_levelIntegral_le hq (correctionCharge_mono hd hm b)
    (correctionCharge_nonneg hm b d) (y := y) hl k x
  have ht := hu.sqrt_le_cdfTailCost h hb he hd hbd hc hC hh hn hk hv
  refine (mul_le_mul_of_nonneg_left (abs_sub_le v
    (levelIntegral (binaryMass (meanPosteriorLaw a y)) (k+1) x) _) (sqrt_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add ht ?_
  rw [← abs_of_nonneg (sqrt_nonneg (n:ℝ)),← abs_mul,sqrt_mul_levelIntegral_eq_levelIntegral a y hn,
    abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact (div_le_div_of_nonneg_right hi (sqrt_nonneg _)).trans (hk.add_le_polyTail hd hm b 2)

def cdfCellCost (b d c C A H : ℝ) (k : ℕ) :=
  meanScale b d c C H * (1/(√2*d))^(k+1) +
    correctionFactor C A H * polyTail (correctionRate b d) 2 k

theorem tendsto_cdfCellCost (hd : d ∈ Ioo (0:ℝ) 1) (hf : 1 < √2*d) (hbd : b < √2*d)
    (c C A H : ℝ) : Tendsto (cdfCellCost b d c C A H) atTop (𝓝 0) := by
  have hv := hd.1
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 1/(√2*d))
    ((div_lt_one (by positivity)).mpr hf)).comp (tendsto_add_atTop_nat 1)
  unfold cdfCellCost
  simpa only [mul_zero,add_zero,Function.comp_def] using (hs.const_mul (meanScale b d c C H)).add
    ((tendsto_polyTail (correctionRate_mem hd hbd) 2).const_mul (correctionFactor C A H))

theorem CenteredSplits.sqrt_le_cdfCellCost {x : Fin n → I}
    (hu : CenteredSplits P a n H (posteriorSplit a (sampleCode dyadicCode n x)))
    (h : ProcessRegular P a b d c C) (ha : ShapeCeiling a d A)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hh : 0 < H) (hn : 0 < n) (hk : ScaleBracket d n k) (t : I) :
    √(n:ℝ)*|empiricalRamp (sampleCode dyadicCode n x) (k+1) t-empiricalCdf x t| ≤
      cdfCellCost b d c C A H k := by
  let M := correctionFactor C A H
  have hm : 0 ≤ M := by unfold M correctionFactor; positivity
  have hq := h.positive_shape hc
  have hl := hu.abs_countCorrection_le h ha hd.1 hA hb.1 hc hC hh
  have hv := hu.two_pow_mul_le_meanScale (binaryFlow_meanPosteriorLaw hq _) h hb hd hc hC hh hn
  refine (empiricalRamp_remainder_le hq hn (correctionCharge_mono hd hm b)
    (correctionCharge_nonneg hm b d) hl hv k t).trans (add_le_add ?_ ?_)
  · have hd' := hd.1
    have he : √2/d/2 = 1/(√2*d) := by
      field_simp
      rw [sq_sqrt zero_le_two]
    rw [← he,div_pow,← mul_div_assoc,mul_comm (√(n:ℝ))]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk.2 (exp_pos _).le) (by positivity)
  simpa only [pow_one] using hk.add_le_polyTail hd hm b 1

end NonparametricBayes
