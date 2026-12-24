/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Support of independent pairs
A tool for testing the multivariate assertion of GV (2017),
Theorem 4.15, p. 73 and Proposition A.11, p. 513.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace NonparametricBayes

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]

theorem support_product (P : Measure X) (Q : Measure Y) [SFinite Q] :
    (P.prod Q).support = P.support ×ˢ Q.support := by
  ext ⟨x,y⟩
  simp only [mem_prod, Measure.mem_support_iff_forall]
  constructor
  · intro h
    constructor
    · intro s hs
      have hp := h (s ×ˢ univ) (mem_nhds_prod_iff.mpr
        ⟨s,hs,univ,univ_mem,Subset.rfl⟩)
      rw [Measure.prod_prod] at hp
      exact pos_iff_ne_zero.mpr fun hz => hp.ne' (by rw [hz,zero_mul])
    · intro t ht
      have hp := h (univ ×ˢ t) (mem_nhds_prod_iff.mpr
        ⟨univ,univ_mem,t,ht,Subset.rfl⟩)
      rw [Measure.prod_prod] at hp
      exact pos_iff_ne_zero.mpr fun hz => hp.ne' (by rw [hz,mul_zero])
  · rintro ⟨hx,hy⟩ s hs
    obtain ⟨U,hU,V,hV,ht⟩ := mem_nhds_prod_iff.mp hs
    refine lt_of_lt_of_le ?_ (measure_mono ht)
    rw [Measure.prod_prod]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (hx U hU).ne' (hy V hV).ne')

theorem support_dirac_point [T1Space X] [MeasurableSingletonClass X] (x : X) :
    (Measure.dirac x).support = {x} := by
  ext y
  rw [Measure.mem_support_iff_forall, mem_singleton_iff]
  constructor
  · intro h
    by_contra hn
    have hh := h {x}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds hn)
    simp at hh
  · rintro rfl U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one

end NonparametricBayes
