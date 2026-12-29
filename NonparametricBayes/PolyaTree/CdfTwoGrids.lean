/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CdfApproximation

/-! # Passing to a finer empirical grid with an auxiliary tree
Castillo (2017), Theorem 2, p. 2079. Compare two posterior
means to the same empirical ramp, and use the auxiliary mean
again on a finer grid. These estimates use a common sample.
No stochastic independence between the two events is required.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped unitInterval NNReal Topology
namespace NonparametricBayes

theorem BinaryFlow.exists_tendsto_levelIntegral {q u : List Bool → ℝ} (hq : BinaryFlow q u)
    {M : ℝ} (hm : ∀ l, 2^l.length*q l ≤ M) (x : I) :
    ∃ v, Tendsto (fun j => levelIntegral q j x) atTop (𝓝 v) := by
  have hi : Summable (fun j => tentLevel (haarMass q) j x) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)).mul_left M) ?_
    intro j
    let l := pathNode (dyadicCode x) j
    have hl : l.length = j := length_pathNode_eq _ _
    obtain ⟨hp,ht,_⟩ := hq.2 l
    have he : |1-2*u l| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hh := hm l
    rw [hl,mul_comm] at hh
    have hu : q l ≤ M*(2:ℝ)⁻¹^j := by
      rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact hh
    rw [Real.norm_eq_abs,tentLevel_apply,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*(√2)^j)]
    refine (mul_le_of_le_one_right (by positivity) (dyadicTent_le _ _)).trans
      (le_trans ?_ hu)
    change |haarMass q l|/(2*(√2)^j) ≤ q l
    rw [haarMass_flow_eq hq,hl,div_le_iff₀ (by positivity)]
    linarith [mul_le_of_le_one_right (show 0 ≤ (√2)^j*q l by positivity) he,
      show 0 ≤ (√2)^j*q l by positivity]
  refine ⟨q []*(x:ℝ)+∑' j, tentLevel (haarMass q) j x,?_⟩
  have hadd (l) : q (false::l)+q (true::l) = q l := by
    rw [((hq.2 l).2.2.1),((hq.2 l).2.2.2)]
    ring
  simp_rw [levelIntegral_sum hadd]
  exact tendsto_const_nhds.add hi.hasSum.tendsto_sum_nat

def twoGridCost (b d e c C A F H : ℝ) (k m : ℕ) :=
  cdfApproxCost b d d c C A H k + cdfApproxCost b d e c C F H k +
    cdfApproxCost b e e c C F H m + cdfCellCost b e c C F H m

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P]
    {a f : ℕ → ℝ≥0} {n k m : ℕ} {b d e c C A F H : ℝ}

theorem tendsto_twoGridCost (hd : d ∈ Ioo (0:ℝ) 1) (he : e ∈ Ioo (0:ℝ) 1)
    (hbd : b < √2*d) (hbe : b < √2*e) (hf : 1 < √2*e)
    (c C A F H : ℝ) {L J : ℕ → ℕ} (hl : Tendsto L atTop atTop) (hj : Tendsto J atTop atTop) :
    Tendsto (fun n => twoGridCost b d e c C A F H (L n) (J n)) atTop (𝓝 0) := by
  have ht := ((((tendsto_cdfApproxCost hd hbd d c C A H).comp hl).add
    ((tendsto_cdfApproxCost hd hbd e c C F H).comp hl)).add
    ((tendsto_cdfApproxCost he hbe e c C F H).comp hj)).add
    ((tendsto_cdfCellCost he hf hbe c C F H).comp hj)
  simpa only [add_zero,twoGridCost,Function.comp_def] using ht

theorem sqrt_le_twoGridCost {x : Fin n → I}
    (hu : CenteredSplits P a n H (posteriorSplit a (sampleCode dyadicCode n x)))
    (hz : CenteredSplits P f n H (posteriorSplit f (sampleCode dyadicCode n x)))
    (h : ProcessRegular P a b d c C) (hg : ProcessRegular P f b e c C)
    (ha : ShapeCeiling a d A) (hfd : ShapeCeiling f d F) (hfe : ShapeCeiling f e F)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1) (he : e ∈ Ioo (0:ℝ) 1)
    (hbd : b < √2*d) (hbe : b < √2*e) (hc : 0 < c) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hh : 0 < H) (hn : 0 < n)
    (hk : ScaleBracket d n k) (hm : ScaleBracket e n m)
    {t : I} {v : ℝ} (hv : Tendsto (fun j => levelIntegral
      (binaryMass (meanPosteriorLaw a (sampleCode dyadicCode n x))) j t) atTop (𝓝 v)) :
    √(n:ℝ)*|v-empiricalCdf x t| ≤ twoGridCost b d e c C A F H k m := by
  let y := sampleCode dyadicCode n x
  have hq := binaryFlow_meanPosteriorLaw (hg.positive_shape hc) y
  obtain ⟨v',hv'⟩ :=
      hq.exists_tendsto_levelIntegral (hz.two_pow_mul_le_meanScale hq hg hb he hc hC hh hn) t
  have h₁ := hu.sqrt_le_cdfApproxCost h ha hb hd hd hbd hc hC hA hh hn hk hv
  have h₂ := hz.sqrt_le_cdfApproxCost hg hfd hb he hd hbd hc hC hF hh hn hk hv'
  have h₃ := hz.sqrt_le_cdfApproxCost hg hfe hb he he hbe hc hC hF hh hn hm hv'
  have h₄ := hz.sqrt_le_cdfCellCost hg hfe hb he hc hC hF hh hn hm t
  have ht : |v-empiricalCdf x t| ≤ |v-empiricalRamp y (k+1) t| +
      |v'-empiricalRamp y (k+1) t| + |v'-empiricalRamp y (m+1) t| +
      |empiricalRamp y (m+1) t-empiricalCdf x t| := by
    rw [abs_sub_comm v' (empiricalRamp y (k+1) t)]
    exact (abs_sub_le v (empiricalRamp y (m+1) t) _).trans (add_le_add
      ((abs_sub_le v v' _).trans (add_le_add (abs_sub_le v (empiricalRamp y (k+1) t) v') le_rfl))
      le_rfl)
  refine (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)).trans ?_
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄

end NonparametricBayes
