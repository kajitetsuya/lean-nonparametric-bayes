/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.ProfileSum

/-! # Centering above the empirical projection cutoff
Castillo (2017), (11)–(13), p. 2080, and Theorem 3, p. 2081.
The mean is bounded using the true probability scale and the
actual prior shapes, including their slowly varying factor.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
namespace NonparametricBayes

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {a : ℕ → ℝ≥0}
    {n k : ℕ} {s : ℕ → ℝ} {b d c C H A B : ℝ}

def meanScale (b d c C H : ℝ) := exp (2*(∑' j, flowEnvelope b d c C H j))

theorem CenteredSplits.two_pow_mul_le_meanScale {u q : List Bool → ℝ}
    (hu : CenteredSplits P a n H u) (hq : BinaryFlow q u)
    (h : ProcessRegular P a b d c C) (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H) (hn : 0 < n)
    (l : List Bool) : 2^l.length*q l ≤ meanScale b d c C H := by
  have he := flowEnvelope_nonneg hb.1 hd.1 hc hC hh
  have ht := hu.abs_sub_half_le_flowEnvelope h hd.1 hc hh hn (h.positive_shape hc)
  refine (hq.scaled_mass_le he ht l).trans (exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((flowEnvelope_summable hb hd c C H).sum_le_tsum _ fun i _ => he i) zero_le_two

theorem ProfileCut.above_le (hk : ProfileCut d s B n k) (hs : ShapeProfile a d A s)
    (hd : 0 < d) (hB : 0 < B) {j : ℕ} (hj : k < j) :
    √(n:ℝ) ≤ B*(√2)^j*√(a j:ℝ) := by
  apply le_of_mul_le_mul_right _ (show 0 < d^j by positivity)
  exact (hk.2 _ hj).trans ((mul_le_mul_of_nonneg_left (hs.2.2 j).2.2.1
    (by positivity : 0 ≤ B*(√2)^j)).trans_eq (mul_assoc _ _ _).symm)

theorem haarMass_flow_eq {q u : List Bool → ℝ} (hq : BinaryFlow q u) (l : List Bool) :
    |haarMass q l| = (√2)^l.length*q l*|1-2*u l| := by
  obtain ⟨hp,_,h₀,h₁⟩ := hq.2 l
  rw [haarMass,h₀,h₁,show q l*u l-q l*(1-u l) = -(q l*(1-2*u l)) by ring,
    abs_mul,abs_neg,abs_mul,abs_of_nonneg hp,abs_of_nonneg (by positivity : 0 ≤ (√2)^l.length),
    mul_assoc]

theorem CenteredSplits.abs_centeringGap_le_meanScale {y : TreeData n}
    (hu : CenteredSplits P a n H (posteriorSplit a y))
    (h : ProcessRegular P a b d c C) (hs : ShapeProfile a d A s)
    (hb : b ∈ Ioo (0:ℝ) 1) (hbd : b ≤ d) (hd : d ∈ Ioo (0:ℝ) 1)
    (hc : 0 < c) (hC : 0 ≤ C) (hh : 0 < H) (hn : 0 < n)
    (hB : 0 < B) (hk : ProfileCut d s B n k) {l : List Bool} (hl : k < l.length) :
    |centeringGap a k y l| ≤ B*meanScale b d c C H*(4*H+2*C*A)*√(l.length+1:ℝ) := by
  let q := binaryMass (meanPosteriorLaw a y)
  let v := |1-2*posteriorSplit a y l|
  let j := l.length
  have hq := binaryFlow_meanPosteriorLaw (h.positive_shape hc) y
  have hp : 0 ≤ q l := (hq.2 l).1
  have hv : 0 ≤ v := abs_nonneg _
  have hm : 0 ≤ meanScale b d c C H := (exp_pos _).le
  rw [centeringGap,projectedHaar,ite_eq_right hl.not_ge,sub_zero,abs_mul,
    abs_of_nonneg (sqrt_nonneg _),haarMass_flow_eq hq]
  calc
    _ ≤ B*(√2)^j*√(a j:ℝ)*((√2)^j*q l*v) :=
      mul_le_mul_of_nonneg_right (hk.above_le hs hd.1 hB hl) (by positivity)
    _ = B*(2^j*q l)*(√(a j:ℝ)*v) := by
      have he : (2:ℝ)^j = ((√2)^j)^2 := by
        rw [← pow_mul,mul_comm j 2,pow_mul,sq_sqrt zero_le_two]
      rw [he]
      ring
    _ ≤ B*meanScale b d c C H*((4*H+2*C*A)*√(l.length+1:ℝ)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (hu.two_pow_mul_le_meanScale hq h hb hd hc hC hh hn l) hB.le)
        (hu.shape_half_le h hs hb.1 hbd hc hC hh l) (by positivity) (by positivity)
    _ = _ := by ring

end NonparametricBayes
