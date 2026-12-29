/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.MixingDraw

/-! # Control of the prior mass uniformly in a deterministic sample
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The same independent factors are used at every sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped unitInterval

def Mixes (α : Measure ℝ) [IsFiniteMeasure α] (D : Measure Draw)
    (V : ℕ → I → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → Measurable (V n) ∧
    (∀ᵐ u ∂(volume : Measure I), V n u ∈ Icc (0:ℝ) 1) ∧
    (∀ y : ℝ, 0 < y → volume {u | 2*(α.real univ*log 2+y) ≤ n*V n u} ≤
      ENNReal.ofReal (exp (-y))) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (x : Fin n → ℝ) (i : Fin n) (B : Ω → Draw), MeasurePreserving B P (bayesianBootstrap x i) →
      ∀ (Q : Measure Draw) [IsProbabilityMeasure Q],
        IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q →
        MeasurePreserving (mixed B (V n)) (simulation D P) Q

theorem exists_mixing_law (α : Measure ℝ) [IsFiniteMeasure α] :
    ∃ (D : Measure Draw) (V : ℕ → I → ℝ), IsProbabilityMeasure D ∧ Mixes α D V := by
  by_cases ha : α univ = 0
  · let p : Draw := ⟨Measure.dirac 0,inferInstance⟩
    refine ⟨Measure.dirac p,fun _ _ => 0,inferInstance,fun n hn =>
      ⟨measurable_const,ae_of_all _ fun _ => ⟨le_rfl,zero_le_one⟩,?_,?_⟩⟩
    · intro y hy
      simp [measureReal_def,ha,show ¬2*y ≤ 0 from not_le.mpr (by positivity)]
    intro Ω m P hP x i B hb Q hQ hq
    have he : IsDirichletProcess (∑ j, Measure.dirac (x j)) Q := by
      simpa [Measure.measure_univ_eq_zero.mp ha] using hq
    rw [mixed_zero,he.unique (isDirichletProcess_bootstrap x i)]
    exact hb.comp measurePreserving_fst_snd
  obtain ⟨D,hD⟩ := (existsUnique_dirichletProcess α ha).exists
  have hp : 0 < α.real univ := ENNReal.toReal_pos ha (measure_ne_top _ _)
  have he (n : ℕ) : ∃ v : I → ℝ, 0 < n →
      MeasurePreserving v (volume : Measure I) (betaMeasure (α.real univ) n) := by
    by_cases hn : 0 < n
    · have := isProbabilityMeasureBeta hp (by positivity : 0 < (n:ℝ))
      obtain ⟨v,hm,hv⟩ := Measure.exists_measurable_map_eq (betaMeasure (α.real univ) n)
      exact ⟨v,fun _ => ⟨hm,hv⟩⟩
    exact ⟨fun _ => 0,fun h => (hn h).elim⟩
  choose V hV using he
  refine ⟨D,V,inferInstance,fun n hn => ?_⟩
  have hv := hV n hn
  have := isProbabilityMeasureBeta hp (by positivity : 0 < (n:ℝ))
  refine ⟨hv.measurable,hv.quasiMeasurePreserving.ae (betaMeasure_support _ _),?_,?_⟩
  · intro y _
    let s := {r : ℝ | 2*(α.real univ*log 2+y) ≤ n*r}
    have hs : MeasurableSet s := measurableSet_le measurable_const (by fun_prop)
    change volume (V n ⁻¹' s) ≤ _
    rw [hv.measure_preimage hs.nullMeasurableSet]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ s)).symm.trans_le
      (ENNReal.ofReal_le_ofReal
        (LaplaceTransform.measureReal_betaMeasure_le_exp_neg hp (by positivity : 0 < (n:ℝ)) y))
  intro Ω m P hP x i B hb Q hQ hq
  exact measurePreserving_mixed hD i hb hv hq

end NonparametricBayes.KieferCoupling
