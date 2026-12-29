/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CdfGrid
public import NonparametricBayes.PolyaTree.ProfileTail
public import NonparametricBayes.PolyaTree.DyadicIntegral

/-! # Cumulative errors from the discarded levels
Castillo (2017), Theorem 2, p. 2079. The sample fluctuation
is summable at every positive prior regularity. Only the
deterministic oscillation requires the half-order condition.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped unitInterval NNReal Topology
namespace NonparametricBayes

def cdfLevelBound (b d c C H : ℝ) (j : ℕ) :=
  4*priorScale (√2)⁻¹ c H j + 2*C*(b/(√2*d))^j

variable {P : Measure (ℕ → Bool)} {a : ℕ → ℝ≥0}
    {n k j : ℕ} {b d e c C H : ℝ}

theorem cdfLevelBound_summable (hb : 0 < b) (hd : 0 < d) (hbd : b < √2*d)
    (c C H : ℝ) : Summable (cdfLevelBound b d c C H) :=
  ((priorScale_summable (show (√2)⁻¹ ∈ Ioo (0:ℝ) 1 from
    ⟨by positivity,inv_lt_one_of_one_lt₀ one_lt_sqrt_two⟩) c H).mul_left 4).add
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ b/(√2*d))
      ((div_lt_one (by positivity)).mpr hbd)).mul_left (2*C))

theorem sqrt_mul_splitScale_le_priorScale (hc : 0 < c) (hh : 0 < H) (hn : 0 < n) (e : ℝ) (j : ℕ) :
    √(n:ℝ)*splitScale n e c H j ≤ priorScale (√2)⁻¹ c H j * 2^j := by
  have ht : √(j+1:ℝ) ≤ (j+1:ℝ) :=
    sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α := ℝ) j]⟩
  apply (splitScale_scaled_le hc hh hn e j).trans
  have he : (√2)⁻¹*2 = √2 := by
    rw [inv_mul_eq_div,div_eq_iff (by positivity),mul_self_sqrt zero_le_two]
  rw [priorScale,mul_assoc _ ((√2)⁻¹^j),← mul_pow,he]
  gcongr

theorem ScaleBracket.oscillation_le (hk : ScaleBracket d n k)
    (hd : d ∈ Ioo (0:ℝ) 1) (hb : 0 < b) (hj : k < j) :
    √(n:ℝ)*b^j ≤ (b/(√2*d))^j*2^j := by
  have hv := hd.1
  have ht : 1 ≤ √2/d := (one_le_div hv).mpr (hd.2.le.trans one_lt_sqrt_two.le)
  have he : √2/d*b = b/(√2*d)*2 := by
    field_simp
    rw [sq_sqrt zero_le_two]
  refine (mul_le_mul_of_nonneg_right (hk.2.trans (pow_le_pow_right₀ ht hj))
    (pow_pos hb _).le).trans_eq ?_
  rw [← mul_pow,← mul_pow,he]

theorem CenteredSplits.sqrt_le_cdfLevelBound [IsProbabilityMeasure P] {u : List Bool → ℝ}
    (hu : CenteredSplits P a n H u) (h : ProcessRegular P a b e c C)
    (hb : 0 < b) (he : 0 < e) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H) (hn : 0 < n)
    (hk : ScaleBracket d n k) (l : List Bool) (hl : k < l.length) :
    √(n:ℝ)*|1-2*u l| ≤ cdfLevelBound b d c C H l.length * 2^l.length := by
  have ha := h.positive_shape hc
  have hv : |1-2*u l| ≤ 4*splitScale n e c H l.length + 2*C*b^l.length := by
    rw [show 1-2*u l = -2*(u l-1/2) by ring,abs_mul,abs_neg,abs_of_pos zero_lt_two]
    linarith [abs_sub_le (u l) (shrinkSplit a n P l) (1/2),hu l,
      abs_shrinkSplit_le P n ha l,(h l).2.1,h.branchRadius_le_splitScale he hc hh hn ha l]
  refine (mul_le_mul_of_nonneg_left hv (sqrt_nonneg _)).trans ?_
  unfold cdfLevelBound
  linarith [sqrt_mul_splitScale_le_priorScale hc hh hn e l.length,
    mul_le_mul_of_nonneg_left (hk.oscillation_le hd hb hl) hC]

theorem CenteredSplits.sqrt_le_meanScale [IsProbabilityMeasure P] {u q : List Bool → ℝ}
    (hu : CenteredSplits P a n H u) (hq : BinaryFlow q u)
    (h : ProcessRegular P a b e c C)
    (hb : b ∈ Ioo (0:ℝ) 1) (he : e ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H) (hn : 0 < n)
    (hk : ScaleBracket d n k) (hj : k < j) (x : I) :
    √(n:ℝ)*|tentLevel (haarMass q) j x| ≤
      meanScale b e c C H*cdfLevelBound b d c C H j := by
  let l := pathNode (dyadicCode x) j
  have hl : l.length = j := length_pathNode_eq _ _
  have hp := (hq.2 l).1
  have hx := hu.two_pow_mul_le_meanScale hq h hb he hc hC hh hn l
  have hv := hu.sqrt_le_cdfLevelBound h hb.1 he.1 hd hc hC hh hn hk l (by omega)
  rw [hl] at hx hv
  have h₀ := le_trans (by positivity : 0 ≤ √(n:ℝ)*|1-2*u l|) hv
  have ht := nonneg_of_mul_nonneg_left h₀ (by positivity : 0 < (2:ℝ)^j)
  have h₁ := mul_le_mul_of_nonneg_left hv hp
  have h₂ := mul_le_mul_of_nonneg_right hx ht
  rw [tentLevel_apply,abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*(√2)^j)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (dyadicTent_le _ _)) (sqrt_nonneg _)).trans ?_
  change √(n:ℝ)*(|haarMass q l|/(2*(√2)^j)) ≤ _
  rw [haarMass_flow_eq hq,hl,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h₃ : 0 ≤ meanScale b e c C H*cdfLevelBound b d c C H j :=
    mul_nonneg (exp_pos _).le ht
  have h₄ : √(n:ℝ)*(q l*|1-2*u l|) ≤ meanScale b e c C H*cdfLevelBound b d c C H j :=
    by linarith
  linarith [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (√2)^j by positivity),
    mul_nonneg h₃ (show 0 ≤ (√2)^j by positivity)]

end NonparametricBayes
