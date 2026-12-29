/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.SupportProduct
public import NonparametricBayes.Dirichlet.WeakSupport
public import NonparametricBayes.Dirichlet.Sethuraman

/-! # Pointwise atomlessness does not suffice for multivariate KS support
GV (2017), Theorem 4.15, p. 73 and Proposition A.11, p. 513. The base is
uniform on the rectangle (-1,0) × (0,1). The target is uniform on its
right edge. Lower orthants with upper corner (r,1), r < 0, already
give a supremum discrepancy of one.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.Examples

def leftStrip : Measure ℝ := volume.restrict (Ioo (-1) 0)
def edgeHeight : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure leftStrip := ⟨by simp [leftStrip, Real.volume_Ioo]⟩
instance : IsProbabilityMeasure edgeHeight := ⟨by simp [edgeHeight, Real.volume_Ioo]⟩

def stripBase : Measure (ℝ × ℝ) := leftStrip.prod edgeHeight
instance : IsProbabilityMeasure stripBase := by unfold stripBase; infer_instance

def edgeTarget : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨(Measure.dirac 0).prod edgeHeight, inferInstance⟩

theorem edgeTarget_atomless (z : ℝ × ℝ) :
    (edgeTarget : Measure (ℝ × ℝ)) {z} = 0 := by
  have he : ({z} : Set (ℝ × ℝ)) = ({z.1} : Set ℝ) ×ˢ {z.2} := by ext; simp [Prod.ext_iff]
  rw [he]
  change ((Measure.dirac (0 : ℝ)).prod edgeHeight) _ = _
  rw [Measure.prod_prod]
  simp [edgeHeight]

theorem leftStrip_boundary : 0 ∈ leftStrip.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨V,hVU,hV,hx⟩ := mem_nhds_iff.mp hU
  have hh : (0 : ℝ) ∈ closure (Ioo (-1) 0) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  apply lt_of_lt_of_le _ (measure_mono hVU)
  rw [leftStrip, Measure.restrict_apply hV.measurableSet]
  exact (hV.inter isOpen_Ioo).measure_pos volume (mem_closure_iff.mp hh V hV hx)

theorem edgeTarget_mem_weak_support {D : Measure (ProbabilityMeasure (ℝ × ℝ))}
    [IsProbabilityMeasure D] (h : IsDirichletProcess stripBase D) :
    edgeTarget ∈ D.support := by
  rw [h.mem_support_iff]
  change ((Measure.dirac (0 : ℝ)).prod edgeHeight).support ⊆ (leftStrip.prod edgeHeight).support
  rw [support_product, support_product, support_dirac_point]
  exact prod_mono (singleton_subset_iff.mpr leftStrip_boundary) Subset.rfl

def edgeOrthant (r : ℝ) := Iic r ×ˢ Iic (1 : ℝ)

theorem edgeTarget_orthant {r : ℝ} (hr : r < 0) :
    (edgeTarget : Measure (ℝ × ℝ)) (edgeOrthant r) = 0 := by
  change ((Measure.dirac (0 : ℝ)).prod edgeHeight) _ = _
  rw [edgeOrthant, Measure.prod_prod, Measure.dirac_apply' _ measurableSet_Iic]
  simp [not_le.mpr hr]

/-- A countable family of lower orthants completely separates the target
from almost every draw, at every tolerance below one. -/
theorem edgeTarget_separation {D : Measure (ProbabilityMeasure (ℝ × ℝ))}
    [IsProbabilityMeasure D] (h : IsDirichletProcess stripBase D) :
    ∀ᵐ Q ∂D, ∀ ε : ℝ, ε < 1 →
      ∃ r : ℝ, ε < |(↑(Q : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)).real (edgeOrthant r) -
        (edgeTarget : Measure (ℝ × ℝ)).real (edgeOrthant r)| := by
  let A : Set (ℝ × ℝ) := Iio 0 ×ˢ Iic 1
  have hA : MeasurableSet A := measurableSet_Iio.prod measurableSet_Iic
  have hfull : stripBase A = 1 := by
    unfold A
    rw [stripBase, Measure.prod_prod]
    have hl : leftStrip (Iio 0) = 1 := by
      unfold leftStrip
      rw [Measure.restrict_apply measurableSet_Iio, inter_eq_self_of_subset_right
        (show Ioo (-1 : ℝ) 0 ⊆ Iio 0 from fun _ h => h.2)]
      simp [Real.volume_Ioo]
    have hh : edgeHeight (Iic 1) = 1 := by
      unfold edgeHeight
      rw [Measure.restrict_apply measurableSet_Iic, inter_eq_self_of_subset_right
        (show Ioo (0 : ℝ) 1 ⊆ Iic 1 from fun _ h => h.2.le)]
      simp [Real.volume_Ioo]
    rw [hl,hh,one_mul]
  have hz : stripBase Aᶜ = 0 := by rw [measure_compl hA (measure_ne_top _ _),hfull,measure_univ,tsub_self]
  let S := fun i : ↥(Iio (0 : ℚ)) => edgeOrthant (i.val : ℝ)
  have hm : Monotone S := by
    intro i j hij
    exact prod_mono (Iic_subset_Iic.mpr (by exact_mod_cast (show i.val ≤ j.val from hij))) Subset.rfl
  have he : A = ⋃ i, S i := by
    ext z
    rw [mem_iUnion]
    constructor
    · intro hz
      obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn (show z.1 < 0 from hz.1)
      exact ⟨⟨r, by exact_mod_cast h₂⟩, h₁.le, hz.2⟩
    · rintro ⟨i,hi⟩
      exact ⟨lt_of_le_of_lt hi.1 (by exact_mod_cast (show i.val < 0 from i.property)), hi.2⟩
  filter_upwards [h.ae_eval_one_eq_one hA hz] with Q hQ
  intro ε hε
  rw [he,hm.measure_iUnion] at hQ
  have hp : ENNReal.ofReal ε < ⨆ i, (↑(Q : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) (S i) := by
    rw [hQ]
    exact ENNReal.ofReal_lt_one.mpr hε
  obtain ⟨i,hi⟩ := lt_iSup_iff.mp hp
  refine ⟨i.val, ?_⟩
  have hneg : (i.val : ℝ) < 0 := by exact_mod_cast (show i.val < 0 from i.property)
  rw [Measure.real, Measure.real, edgeTarget_orthant hneg, ENNReal.toReal_zero, sub_zero,
    abs_of_nonneg ENNReal.toReal_nonneg]
  rcases le_or_gt 0 ε with h|h
  · exact (ENNReal.ofReal_lt_iff_lt_toReal h (measure_ne_top _ _)).mp hi
  exact h.trans_le ENNReal.toReal_nonneg

/-- A target without point masses belongs to the weak support but a
uniform neighborhood of radius one half has probability zero, even if
the tests are restricted to the lower orthants with second cutoff one. -/
theorem weak_not_ks :
    ∃ D : ProbabilityMeasure (ProbabilityMeasure (ℝ × ℝ)),
      IsDirichletProcess stripBase (D : Measure _) ∧
      (∀ z, (edgeTarget : Measure (ℝ × ℝ)) {z} = 0) ∧
      edgeTarget ∈ (D : Measure (ProbabilityMeasure (ℝ × ℝ))).support ∧
      (D : Measure (ProbabilityMeasure (ℝ × ℝ))) {Q : ProbabilityMeasure (ℝ × ℝ) |
        ∀ r : ℝ, |(Q : Measure (ℝ × ℝ)).real (edgeOrthant r) -
          (edgeTarget : Measure (ℝ × ℝ)).real (edgeOrthant r)| ≤ 1/2} = 0 := by
  obtain ⟨D,hD,_⟩ := existsUnique_dirichletProcess stripBase (by simp)
  refine ⟨D,hD,edgeTarget_atomless,edgeTarget_mem_weak_support hD,?_⟩
  apply measure_mono_null _ (ae_iff.mp (edgeTarget_separation hD))
  intro Q hQ he
  obtain ⟨r,hr⟩ := he (1/2) (by norm_num)
  exact (not_lt_of_ge (hQ r)) hr

end NonparametricBayes.Examples
