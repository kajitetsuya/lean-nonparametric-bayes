/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CellProjection
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-! # Identification of the limiting density along a path
GV (2017), (3.18) and (7.1), pp. 44–45 and 165–166.
The cell approximation is a conditional expectation under
the reference law. Convergence holds outside one null set.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal Topology
namespace NonparametricBayes

variable {A : Type*} [MeasurableSpace A]

@[instance_reducible] def pathSigma (A : Type*) [MeasurableSpace A] (n : ℕ) : MeasurableSpace (ℕ → A) where
  MeasurableSet' s := MeasurableSet s ∧ ∀ x y, y ∈ pathCell x n → (y ∈ s ↔ x ∈ s)
  measurableSet_empty := ⟨.empty,fun _ _ _ => Iff.rfl⟩
  measurableSet_compl s hs := ⟨hs.1.compl,fun x y h => not_congr (hs.2 x y h)⟩
  measurableSet_iUnion f hf := by
    refine ⟨.iUnion (fun i => (hf i).1),?_⟩
    intro x y h
    simp only [mem_iUnion]
    exact exists_congr fun i => (hf i).2 x y h

def pathFiltration (A : Type*) [MeasurableSpace A] : Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ => A)) where
  seq := pathSigma A
  mono' := fun _ _ h _ hs => ⟨hs.1,fun x y hx => hs.2 x y fun i hi => hx i (hi.trans_le h)⟩
  le' := fun _ _ hs => hs.1

theorem iSup_seq_pathFiltration_eq_pi :
    (⨆ n, pathFiltration A n) = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le fun n => (pathFiltration A).le n) ?_
  refine le_trans pi_eq_generateFrom_projections.le ?_
  refine generateFrom_le ?_
  rintro _ ⟨i,s,hs,rfl⟩
  apply (le_iSup (pathFiltration A) (i+1))
  refine ⟨measurable_pi_apply i hs,?_⟩
  intro x y hy
  change y i ∈ s ↔ x i ∈ s
  rw [hy i (by omega)]

variable [MeasurableSingletonClass A] [Countable A]
    {P μ : Measure (ℕ → A)} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

theorem cell_mass_measurable (P : Measure (ℕ → A)) [IsProbabilityMeasure P] (n : ℕ) :
    Measurable[pathFiltration A n] (fun x => P (pathCell x n)) := by
  have hm : Measurable (fun x => P (pathCell x n)) :=
    (measurable_cell_mass (Kernel.const Unit P) n).comp ((measurable_const (a := ())).prodMk measurable_id)
  intro s hs
  refine ⟨hm hs,?_⟩
  intro x y hy
  have he : pathCell y n = pathCell x n := by
    ext z
    rw [pathCell_iff,pathCell_iff,(pathCell_iff x y n).mp hy]
  simp only [mem_preimage,he]

theorem toReal_measure_pathCell_ae_eq_condExp_seq (ha : P ≪ μ) {c : ℝ≥0∞} (hc : c ≠ ∞)
    {n : ℕ} (h : ∀ x, c * μ (pathCell x n) = 1) :
    (fun x => (c * P (pathCell x n)).toReal) =ᵐ[μ]
      μ[fun x => (P.rnDeriv μ x).toReal | pathFiltration A n] := by
  let g := fun x => c * P (pathCell x n)
  have hg : Measurable[pathFiltration A n] g := measurable_const.mul (cell_mass_measurable P n)
  have hm := hg.mono ((pathFiltration A).le n) le_rfl
  have hf : (∫⁻ x, g x ∂μ) ≠ ∞ := by
    rw [← setLIntegral_univ]
    exact (pathCell_projection_eq (P := P) n c hc h MeasurableSet.univ
      (fun _ _ _ => Iff.rfl)).trans_ne (measure_ne_top _ _)
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  refine ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration A).le n)
    Measure.integrable_toReal_rnDeriv (fun _ _ _ => hi.integrableOn) ?_
    hg.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨hs',hu⟩ := (show MeasurableSet[pathSigma A n] s from hs)
  rw [integral_toReal hm.aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top hm hf)),
    Measure.setIntegral_toReal_rnDeriv_eq_withDensity',Measure.withDensity_rnDeriv_eq _ _ ha,
    measureReal_def]
  · exact congrArg ENNReal.toReal (pathCell_projection_eq _ _ hc h hs' hu)
  · exact hs'

theorem tendsto_path_density (ha : P ≪ μ) {c : ℕ → ℝ≥0∞} (hc : ∀ n, c n ≠ ∞)
    (h : ∀ n x, c n * μ (pathCell x n) = 1) :
    ∀ᵐ x ∂μ, Tendsto (fun n => c n * P (pathCell x n)) atTop (𝓝 (P.rnDeriv μ x)) := by
  have hm : StronglyMeasurable[⨆ n, pathFiltration A n] (fun x => (P.rnDeriv μ x).toReal) := by
    rw [iSup_seq_pathFiltration_eq_pi]
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
  have ht := Measure.integrable_toReal_rnDeriv.tendsto_ae_condExp (ℱ := pathFiltration A) hm
  have he := ae_all_iff.mpr fun n => toReal_measure_pathCell_ae_eq_condExp_seq ha (hc n) (h n)
  filter_upwards [he,ht,Measure.rnDeriv_ne_top P μ] with x hx hy hz
  have hh := ENNReal.tendsto_ofReal (hy.congr (fun n => (hx n).symm))
  simpa only [ENNReal.ofReal_toReal hz,ENNReal.ofReal_toReal
    (ENNReal.mul_ne_top (hc _) (measure_ne_top _ _))] using hh

end NonparametricBayes
