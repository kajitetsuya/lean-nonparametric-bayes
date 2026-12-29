/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.DirichletMixture

/-! # Convex mixtures of independent Dirichlet processes
A process generalization of GV (2017), Proposition G.10, p. 567.
The two base measures may overlap arbitrarily. The mixing proportion
is independent of both processes and has the ordinary beta density.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X]

/-- Convex combination with a total definition for weights off [0,1]. -/
def convexDraw (z : (ProbabilityMeasure X × ProbabilityMeasure X) × ℝ) :
    ProbabilityMeasure X :=
  if h : z.2 ∈ Icc 0 1 then
    ⟨ENNReal.ofReal z.2 • (z.1.1 : Measure X) +
      ENNReal.ofReal (1-z.2) • (z.1.2 : Measure X), ⟨by
        simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add h.1 (sub_nonneg.mpr h.2), add_sub_cancel, ENNReal.ofReal_one]⟩⟩
  else z.1.1

theorem convexDraw_coe (p q : ProbabilityMeasure X) {v : ℝ} (hv : v ∈ Icc 0 1) :
    (convexDraw ((p,q),v) : Measure X) =
      ENNReal.ofReal v • (p : Measure X) + ENNReal.ofReal (1-v) • (q : Measure X) := by
  simp [convexDraw, hv]

theorem measurable_convexDraw : Measurable (convexDraw (X := X)) := by
  let Z := (ProbabilityMeasure X × ProbabilityMeasure X) × ℝ
  refine Measurable.subtype_mk (f := fun z : Z => (convexDraw z : Measure X))
    (h := fun z => (convexDraw z).property) ?_
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let p := fun z : Z => (z.1.1 : Measure X) s
  let q := fun z : Z => (z.1.2 : Measure X) s
  have hp : Measurable p := (Measure.measurable_coe hs).comp
    (measurable_subtypeVal.comp measurable_fst.fst)
  have hq : Measurable q := (Measure.measurable_coe hs).comp
    (measurable_subtypeVal.comp measurable_fst.snd)
  have he : (fun z : Z => (convexDraw z : Measure X) s) =
      fun z => if z.2 ∈ Icc 0 1 then
        ENNReal.ofReal z.2 * p z + ENNReal.ofReal (1-z.2) * q z else p z := by
    funext z
    by_cases h : z.2 ∈ Icc 0 1 <;> simp [convexDraw,h,p,q]
  rw [he]
  exact Measurable.ite (measurable_snd measurableSet_Icc)
    ((measurable_snd.ennreal_ofReal.mul hp).add
      ((measurable_const.sub measurable_snd).ennreal_ofReal.mul hq)) hp

theorem partitionVector_eq_convexVector {I : Type*} (f : X → I) (p q : ProbabilityMeasure X)
    {v : ℝ} (hv : v ∈ Icc 0 1) :
    partitionVector f (convexDraw ((p,q),v)) =
      convexVector ((partitionVector f p, partitionVector f q), v) := by
  funext i
  simp only [partitionVector, convexDraw_coe p q hv, Measure.real, add_apply,
    smul_apply, smul_eq_mul, convexVector, Pi.add_apply, Pi.smul_apply]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hv.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hv.2)]

variable {α β : Measure X} [IsFiniteMeasure α] [IsFiniteMeasure β]
    {D Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] [IsProbabilityMeasure Q]

/-- Mix the processes on a canonical product space. -/
def betaProcessMixture (D Q : Measure (ProbabilityMeasure X)) (a b : ℝ) :
    Measure (ProbabilityMeasure X) :=
  ((D.prod Q).prod (betaMeasure a b)).map convexDraw

theorem isProbabilityMeasure_betaProcessMixture {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaProcessMixture D Q a b) := by
  have hp := isProbabilityMeasureBeta ha hb
  exact ⟨by rw [betaProcessMixture, Measure.map_apply measurable_convexDraw MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- Adding the two bases corresponds in law to a beta mixture of the two
independently sampled random probability measures. -/
theorem IsDirichletProcess.beta_mixture (h : IsDirichletProcess α D)
    (k : IsDirichletProcess β Q) :
    letI : IsProbabilityMeasure (betaProcessMixture D Q (α.real univ) (β.real univ)) :=
      isProbabilityMeasure_betaProcessMixture (D := D) (Q := Q)
        (ENNReal.toReal_pos h.1 (measure_ne_top _ _)) (ENNReal.toReal_pos k.1 (measure_ne_top _ _))
    IsDirichletProcess (α + β) (betaProcessMixture D Q (α.real univ) (β.real univ)) := by
  constructor
  · rw [add_apply]
    exact (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.mpr h.1) bot_le).ne'
  intro I _ _ _ f hf
  let a := partitionShape f α
  let b := partitionShape f β
  have ha : ∑ i, a i = (α univ).toNNReal := by
    simpa only [a, ENNReal.toNNReal_coe] using congrArg ENNReal.toNNReal
        (partitionShape_total_eq hf α)
  have hb : ∑ i, b i = (β univ).toNNReal := by
    simpa only [b, ENNReal.toNNReal_coe] using congrArg ENNReal.toNNReal
        (partitionShape_total_eq hf β)
  have hs : partitionShape f (α + β) = a+b := by
    funext i
    rw [partitionShape, add_apply, ENNReal.toNNReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  have h₁ := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  have h₂ := ENNReal.toReal_pos k.1 (measure_ne_top _ _)
  let B := betaMeasure (α.real univ) (β.real univ)
  have hp : IsProbabilityMeasure B := isProbabilityMeasureBeta h₁ h₂
  let L := Prod.map (partitionVector f) (partitionVector f)
  have hl : Measurable L := (measurable_partitionVector hf).prodMap (measurable_partitionVector hf)
  have hm : ((D.prod Q).prod B).map (Prod.map L id) = ((dirichletLaw a).prod (dirichletLaw b)).prod B := by
    rw [← Measure.map_prod_map _ _ hl measurable_id, Measure.map_id]
    unfold L
    rw [← Measure.map_prod_map _ _ (measurable_partitionVector hf) (measurable_partitionVector hf),
      h.2 I f hf, k.2 I f hf]
  have hd := map_convexVector_eq_dirichletLaw a b
    (by rw [ha]; exact ENNReal.toNNReal_pos h.1 (measure_ne_top _ _))
    (by rw [hb]; exact ENNReal.toNNReal_pos k.1 (measure_ne_top _ _))
  rw [ha, hb] at hd
  rw [betaProcessMixture, Measure.map_map (measurable_partitionVector hf) measurable_convexDraw, hs]
  refine Eq.trans ?_ hd
  change _ = (((dirichletLaw a).prod (dirichletLaw b)).prod B).map convexVector
  rw [← hm, Measure.map_map measurable_convexVector (hl.prodMap measurable_id)]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (betaMeasure_support (α.real univ) (β.real univ))] with z hz
  exact partitionVector_eq_convexVector f z.1.1 z.1.2 hz

end NonparametricBayes
