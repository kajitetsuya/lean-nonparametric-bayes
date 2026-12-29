/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.DisjointFrame
public import NonparametricBayes.GaussianProcess.NormalProduct

/-! # A varying orthonormal system with polynomial suprema
Nieman and Szabó, arXiv:2504.03321v1, PDF p. 6, (10)–(13).
Use the first m disjoint blocks as common features and the
selected part of block m as the last feature. The last
coordinate has index m+1 in the source's numbering.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Classical
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] isProbabilityMeasure_design

abbrev Axis (m : ℕ) := Option (Fin m)
abbrev Coeff (m : ℕ) := Axis m → ℝ

def index {m : ℕ} : Axis m → ℕ
  | some i => i.val+1
  | none => m+1

def site {m : ℕ} (S : Label m) : Axis m → Set Point
  | some i => block i.val
  | none => spikeSet S

def weight (m : ℕ) : Axis m → ℝ
  | some i => blockMass i.val
  | none => spikeMass m

variable {m : ℕ}

theorem index_pos (i : Axis m) : 0 < index i := by cases i <;> simp [index]

theorem weight_pos (i : Axis m) : 0 < weight m i := by
  cases i with
  | none => exact spikeMass_pos _
  | some i => exact blockMass_pos _

theorem disjointFrame_design (S : Label m) : DisjointFrame design (site S) (weight m) := by
  refine ⟨fun _ => (Set.to_countable _).measurableSet,weight_pos,?_,?_⟩
  · intro i
    cases i with
    | none => exact measure_design_spikeSet_eq_ofReal_spikeMass S
    | some i => exact measure_design_block_eq_ofReal_blockMass _
  intro i j x hi hj
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      have hx : x.1 = m := hi.1
      have hy : x.1 = j.val := hj
      omega
  | some i =>
    have hx : x.1 = i.val := hi
    cases j with
    | none =>
      have hy : x.1 = m := hj.1
      omega
    | some j =>
      have hy : x.1 = j.val := hj
      exact congrArg some (Fin.ext (hx.symm.trans hy))

theorem weight_inverse_le (i : Axis m) :
    (weight m i)⁻¹ ≤ 4*(index i:ℝ)^8 := by
  cases i with
  | none =>
    rw [weight,index,spikeMass_eq,one_div,inv_inv,Nat.cast_add_one]
    have he : ((m:ℝ)+2) ≤ 2*(m+1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*((m:ℝ)+1)^7 by positivity)).trans_eq
      (by ring)
  | some j =>
    rw [weight,index,blockMass,one_div,inv_inv,Nat.cast_add_one]
    have ht : 1 ≤ (j.val:ℝ)+1 := by simp
    have hp := pow_le_pow_right₀ ht (by decide : 2 ≤ 8)
    nlinarith

def basis (S : Label m) := cellVector (site S) (weight m)

theorem abs_basis_le (S : Label m) (i : Axis m) (x : Point) :
    |basis S i x| ≤ 2*(index i:ℝ)^4 := by
  refine ((disjointFrame_design S).abs_cellVector_le_inv_sqrt i x).trans
      (le_of_sq_le_sq ?_ (by positivity))
  rw [inv_pow,sq_sqrt (weight_pos i).le]
  exact (weight_inverse_le i).trans_eq (by ring)

theorem orthonormal_eq (S : Label m) (i j : Axis m) :
    (∫ x, basis S i x * basis S j x ∂design) = if i = j then 1 else 0 :=
  (disjointFrame_design S).integral_cellVector_eq_ite i j

def signal (S : Label m) := cellSeries (site S) (weight m)

theorem signal_measurable (S : Label m) :
    Measurable (Function.uncurry (signal S)) := by
  unfold Function.uncurry signal cellSeries
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_of_countable (cellVector (site S) (weight m) i)).comp measurable_snd)

theorem integral_design_eq_sum (S : Label m) (z : Coeff m) :
    (∫ x, (signal S z x)^2 ∂design) = ∑ i, (z i)^2 :=
  (disjointFrame_design S).integral_sq_cellSeries_eq_sum z

theorem signal_eq_sqrt_spikeMass (S : Label m) (z : Coeff m) {x : Point} (hx : x ∈ spikeSet S) :
    signal S z x = z none / √(spikeMass m) :=
  (disjointFrame_design S).cellSeries_eq_sqrt z (i := none) hx

theorem signal_eq_sqrt_blockMass (S : Label m) (z : Coeff m) (i : Fin m)
    {x : Point} (hx : x.1 = i.val) :
    signal S z x = z (some i) / √(blockMass i.val) :=
  (disjointFrame_design S).cellSeries_eq_sqrt z (i := some i) hx

theorem signal_zero (S : Label m) (z : Coeff m) {x : Point}
    (h : m ≤ x.1) (hx : x ∉ spikeSet S) : signal S z x = 0 := by
  unfold signal cellSeries
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : x ∉ site S i := by
    cases i with
    | none => exact hx
    | some j => exact fun he => (show x.1 ≠ j.val by omega) he
  rw [cellVector,indicator_of_notMem hi,mul_zero]

theorem signal_ne_zero_iff (S : Label m) {z : Coeff m} (hz : z none ≠ 0) (j : ℕ) :
    signal S z (m,j) ≠ 0 ↔ j ∈ S.val := by
  have hp := spikeMass_pos m
  constructor
  · intro h
    by_contra hn
    exact h (signal_zero S z (x := (m,j)) le_rfl (fun he => hn he.2))
  intro h
  rw [signal_eq_sqrt_spikeMass S z (show (m,j) ∈ spikeSet S from ⟨rfl,h⟩)]
  exact div_ne_zero hz (sqrt_pos.mpr hp).ne'

theorem signal_injective (S T : Label m) {z u : Coeff m} (hz : z none ≠ 0)
    (hu : u none ≠ 0) (he : signal S z = signal T u) : S = T ∧ z = u := by
  have ht : S = T := by
    apply Subtype.ext
    ext j
    rw [← signal_ne_zero_iff S hz,← signal_ne_zero_iff T hu,he]
  subst T
  refine ⟨rfl,?_⟩
  funext i
  have hp := weight_pos i
  have hn : (site S i).Nonempty := by
    apply nonempty_of_measure_ne_zero (μ := design)
    rw [(disjointFrame_design S).2.2.1]
    exact (ENNReal.ofReal_pos.mpr hp).ne'
  obtain ⟨x,hx⟩ := hn
  have hh := congrFun he x
  unfold signal at hh
  rw [(disjointFrame_design S).cellSeries_eq_sqrt z hx,
      (disjointFrame_design S).cellSeries_eq_sqrt u hx] at hh
  exact (div_left_inj₀ (sqrt_pos.mpr hp).ne').mp hh

end NonparametricBayes.SpikeSlabGrid
