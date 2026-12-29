/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.LabelPenalty
public import NonparametricBayes.Variational.OracleRadius

/-! # Gaussian proposals on a disjoint grid
Nieman and Szabó, arXiv:2504.03321v1, PDF pp. 4–8.
The label is recovered from the path whenever its last
coefficient is nonzero. Thus the label penalty computed on
codes is also the penalty for the actual hierarchical prior.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal
namespace NonparametricBayes.SpikeSlabGrid

attribute [local instance] cells_nonempty

def coeffLaw {m : ℕ} (v : Axis m → ℝ≥0) := normalProduct (fun _ => 0) v

theorem isProbabilityMeasure_coeffLaw {m : ℕ} (v : Axis m → ℝ≥0) :
    IsProbabilityMeasure (coeffLaw v) := by unfold coeffLaw;infer_instance

attribute [local instance] isProbabilityMeasure_coeffLaw

def codePrior (m : ℕ) : Measure (Code m) :=
  (uniformOn univ).prod (coeffLaw (fun _ => 1))

def codeComponent {m : ℕ} (S : Label m) (v : Axis m → ℝ≥0) : Measure (Code m) :=
  (coeffLaw v).map (Prod.mk S)

def pathPrior (m : ℕ) := (codePrior m).map encode

def pathComponent {m : ℕ} (S : Label m) (v : Axis m → ℝ≥0) :=
  (codeComponent S v).map encode

variable {m : ℕ} {v : Axis m → ℝ≥0}

theorem isProbabilityMeasure_codePrior (m : ℕ) : IsProbabilityMeasure (codePrior m) := by
  unfold codePrior
  infer_instance

theorem isProbabilityMeasure_codeComponent (S : Label m) (v : Axis m → ℝ≥0) :
    IsProbabilityMeasure (codeComponent S v) := by
  constructor
  rw [codeComponent,Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
  simp

attribute [local instance] isProbabilityMeasure_codePrior isProbabilityMeasure_codeComponent

theorem isProbabilityMeasure_pathPrior (m : ℕ) : IsProbabilityMeasure (pathPrior m) := by
  constructor
  rw [pathPrior,Measure.map_apply (measurable_encode _) MeasurableSet.univ]
  simp

theorem isProbabilityMeasure_pathComponent (S : Label m) (v : Axis m → ℝ≥0) :
    IsProbabilityMeasure (pathComponent S v) := by
  constructor
  rw [pathComponent,Measure.map_apply (measurable_encode _) MeasurableSet.univ]
  simp

attribute [local instance] isProbabilityMeasure_pathPrior isProbabilityMeasure_pathComponent

theorem pathComponent_eq_map_signal (S : Label m) (v : Axis m → ℝ≥0) :
    pathComponent S v = (coeffLaw v).map (signal S) := by
  rw [pathComponent,codeComponent,Measure.map_map (measurable_encode _) measurable_prodMk_left]
  rfl

theorem measurePreserving_coeffLaw_last (v : Axis m → ℝ≥0) :
    MeasurePreserving (fun z => z none) (coeffLaw v) (gaussianReal 0 (v none)) :=
  measurePreserving_eval (fun i => gaussianReal 0 (v i)) none

theorem ae_coeffLaw_active_ne_zero (hv : v none ≠ 0) : ∀ᵐ z ∂coeffLaw v, z none ≠ 0 := by
  have hh : ∀ᵐ x ∂gaussianReal 0 (v none), x ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (gaussianReal_absolutelyContinuous _ hv (measure_singleton _))
  exact (measurePreserving_coeffLaw_last v).quasiMeasurePreserving.ae hh

theorem ae_codeComponent_active_mem_active (S : Label m) (hv : v none ≠ 0) :
    ∀ᵐ z ∂codeComponent S v, z ∈ active m := by
  exact (ae_map_iff (show Measurable (Prod.mk S : Coeff m → Code m) from
    measurable_prodMk_left).aemeasurable (measurableSet_active m)).mpr
      (ae_coeffLaw_active_ne_zero hv)

theorem ae_codePrior_active_mem_active (m : ℕ) : ∀ᵐ z ∂codePrior m, z ∈ active m :=
  (measurePreserving_snd (μ := uniformOn (univ : Set (Label m)))
    (ν := coeffLaw (m := m) (fun _ => 1))).quasiMeasurePreserving.ae
      (ae_coeffLaw_active_ne_zero (v := fun _ => 1) one_ne_zero)

def varianceCharge (v : ℝ≥0) := normalKL 0 0 v 1

theorem coeffLaw_kl (hv : ∀ i, v i ≠ 0) :
    klDiv (coeffLaw v) (coeffLaw (m := m) (fun _ => 1)) ≠ ∞ ∧
    (klDiv (coeffLaw v) (coeffLaw (m := m) (fun _ => 1))).toReal =
      ∑ i, varianceCharge (v i) := by
  obtain ⟨hf,he,_⟩ := exists_normalProduct_information (fun _ => 0) (fun _ => 0) hv
    (w := fun _ => 1) (fun _ => one_ne_zero)
  exact ⟨hf.ne,he⟩

theorem component_kl (S : Label m) (hv : ∀ i, v i ≠ 0) :
    klDiv (pathComponent S v) (pathComponent S (fun _ => 1)) ≠ ∞ ∧
    (klDiv (pathComponent S v) (pathComponent S (fun _ => 1))).toReal =
      ∑ i, varianceCharge (v i) := by
  have he := klDiv_map_encode_eq_klDiv (ae_codeComponent_active_mem_active S (hv none))
    (ae_codeComponent_active_mem_active (v := fun _ => 1) S one_ne_zero)
  unfold pathComponent
  rw [he,codeComponent,codeComponent,kl_map_recover measurable_prodMk_left measurable_snd
    (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)]
  exact coeffLaw_kl hv

theorem hierarchical_kl (S : Label m) (hv : ∀ i, v i ≠ 0) :
    klDiv (pathComponent S v) (pathPrior m) ≠ ∞ ∧
    (klDiv (pathComponent S v) (pathPrior m)).toReal =
      (∑ i, varianceCharge (v i)) + log (Fintype.card (Label m)) := by
  have hh := uniform_label_kl S (coeffLaw_kl hv).1
  rw [(coeffLaw_kl hv).2] at hh
  rw [pathComponent,pathPrior,
      klDiv_map_encode_eq_klDiv (ae_codeComponent_active_mem_active S (hv none))
        (ae_codePrior_active_mem_active _)]
  exact hh

theorem measureReal_pathComponent_eq_euclideanMass (S : Label m) (r : ℝ) :
    (pathComponent S (fun _ => 1)).real {f | √(energy f) ≤ r} = euclideanMass (Axis m) r := by
  have he : Measurable (signal S) := (measurable_encode m).comp measurable_prodMk_left
  rw [measureReal_def,pathComponent_eq_map_signal,
    Measure.map_apply he (measurableSet_le measurable_energy.sqrt measurable_const)]
  have hh : signal S ⁻¹' {f | √(energy f) ≤ r} = {z | √(rowEnergy z) ≤ r} := by
    ext z
    rw [mem_preimage,mem_ofPred_eq,energy,integral_design_eq_sum]
    rfl
  rw [hh]
  rfl

end NonparametricBayes.SpikeSlabGrid
