/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.KnotPolynomial
public import NonparametricBayes.Series.UniformGrid
public import Mathlib.MeasureTheory.Function.Floor

/-! # Clamped B-splines as a measurable partition of unity
GV (2017), Appendix E.2, pp. 550–551, properties (i)–(iv).
Use the half-open convention, including at interior knots.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NonparametricBayes

theorem measurable_splineValue (K r : ℕ) (u : ℕ → ℝ → ℝ) (h : ∀ i, Measurable (u i)) :
    Measurable (fun x => splineValue K r x (fun i => u i x)) := by
  induction r generalizing u with
  | zero =>
    have hm : Measurable (fun z : ℝ × ℕ => u z.2 z.1) :=
      measurable_from_prod_countable_left h
    exact hm.comp (measurable_id.prodMk measurable_id.nat_floor)
  | succ r ih =>
    refine ih (fun i x => knotBlend K r x (fun j => u j x) i) ?_
    intro i
    unfold knotBlend
    fun_prop

theorem knotBasis_support {K r : ℕ} {i : Fin (K+r)} {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) K) (h : knotBasis K r i x ≠ 0) :
    ⌊x⌋₊ ≤ i.val ∧ i.val ≤ ⌊x⌋₊+r := by
  by_contra hn
  apply h
  refine (splineValue_congr K r x (v := fun _ => 0) ?_).trans (splineValue_const r hx 0)
  intro j hj hj'
  exact ite_eq_right (fun he => hn (by rw [he];exact ⟨hj,hj'⟩))

theorem knotBasis_nonneg {K r : ℕ} {x : ℝ} (hx : x ∈ Ico (0:ℝ) K) (i : Fin (K+r)) :
    0 ≤ knotBasis K r i x := by
  exact (splineValue_const r hx 0).symm.trans_le
    (splineValue_mono r hx fun j _ _ => by split <;> norm_num)

/-- The B-spline basis of degree `r` with `K` uniform cells on the unit interval. -/
def splineBasis (K r : ℕ) (i : Fin (K+r)) (x : ℝ) : ℝ := knotBasis K r i (x*K)

theorem knot_units_mem_Ico {K : ℕ} [NeZero K] {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    x*K ∈ Ico (0:ℝ) K := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast NeZero.pos K
  exact ⟨mul_nonneg hx.1 hk.le,by simpa using mul_lt_mul_of_pos_right hx.2 hk⟩

theorem unityBasis_unitBase (K r : ℕ) [NeZero K] : UnityBasis unitBase (splineBasis K r) := by
  constructor
  · intro i
    have hm := measurable_splineValue K r (fun j _ => if i.val = j then 1 else 0)
      (fun _ => measurable_const)
    exact hm.comp (measurable_id.mul measurable_const)
  unfold unitBase
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico
    (a := (0:ℝ)) (b := 1))] with x hx
  have ht := knot_units_mem_Ico (K := K) hx
  refine ⟨knotBasis_nonneg ht,?_⟩
  simpa only [splineBasis,one_mul] using
    ((splineValue_eq_sum K r ht (fun _ => 1)).symm.trans (splineValue_const r ht 1))

theorem basisSeries_eq_sub_pow {K : ℕ} [NeZero K] (r : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1)
    (t : ℝ) :
    basisSeries (splineBasis K r) (fun i => knotProduct K r t i.val) x = (t-x*K)^r :=
  (splineValue_eq_sum K r (knot_units_mem_Ico hx) (knotProduct K r t)).symm.trans
    (splineValue_eq_sub_pow r (knot_units_mem_Ico hx) t)

end NonparametricBayes
