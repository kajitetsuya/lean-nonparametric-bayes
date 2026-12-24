/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Variational.RecoverParameter

/-! # Encoding the grid as an actual function space
Nieman and Szabó, arXiv:2504.03321v1, PDF pp. 4–8.
Off a common null hyperplane there is a measurable inverse.
The loss can be read from the resulting path or its coefficients.
-/
@[expose] public section
noncomputable section
open MeasureTheory InformationTheory Set Real Filter
open scoped ENNReal
namespace NonparametricBayes.SpikeSlabGrid

abbrev Code (m : ℕ) := Label m × Coeff m
abbrev Path := Point → ℝ

def encode {m : ℕ} (p : Code m) := signal p.1 p.2

def active (m : ℕ) := {p : Code m | p.2 none ≠ 0}

/-- The squared `L²` norm of a path under the design law. -/
def energy (f : Path) := ∫ x, (f x)^2 ∂design

theorem measurable_encode (m : ℕ) : Measurable (encode (m := m)) := by
  refine measurable_from_prod_countable_right fun S => ?_
  exact Measurable.of_eval fun x => (signal_measurable S).comp measurable_prodMk_right

theorem measurable_active (m : ℕ) : MeasurableSet (active m) :=
  (show Measurable (fun p : Code m => p.2 none) by fun_prop)
    (measurableSet_singleton (0:ℝ)).compl

theorem measurable_energy : Measurable energy := by
  have : IsProbabilityMeasure design := design_probability
  have hm : Measurable (fun z : Path × Point => (z.1 z.2)^2) :=
    measurable_from_prod_countable_left fun x => (measurable_pi_apply x).pow_const _
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := design)).measurable

theorem encode_energy {m : ℕ} (p : Code m) : energy (encode p) = ∑ i, (p.2 i)^2 :=
  signal_energy _ _

theorem active_recovery (m : ℕ) : InjOn encode (active m) := by
  rintro ⟨S,z⟩ hz ⟨T,u⟩ hu h
  obtain ⟨rfl,rfl⟩ := signal_injective S T (z := z) (u := u) hz hu h
  rfl

theorem code_kl {m : ℕ} {P Q : Measure (Code m)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hp : ∀ᵐ p ∂P, p ∈ active m) (hq : ∀ᵐ p ∂Q, p ∈ active m) :
    klDiv (P.map encode) (Q.map encode) = klDiv P Q := by
  have : Nonempty (Label m) := cells_nonempty m
  exact kl_map_injOn (measurable_encode m) (measurable_active m) (active_recovery m) hp hq

theorem spike_le_norm {m : ℕ} (p : Code m) : |p.2 none| ≤ √(energy (encode p)) := by
  rw [encode_energy,← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (Finset.single_le_sum (f := fun i => (p.2 i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ none))

end NonparametricBayes.SpikeSlabGrid
