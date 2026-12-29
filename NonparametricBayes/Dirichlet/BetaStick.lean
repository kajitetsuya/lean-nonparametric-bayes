/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.GammaRatio

/-! # Sethuraman's construction with beta-distributed breaks
GV (2017), Theorem 4.12, p. 72. The given pairs are independent across
time and each pair has product law. They need not live on a canonical
probability space. The random series is identified almost surely.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace NonparametricBayes
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {H α : Measure X} [IsProbabilityMeasure H] [IsFiniteMeasure α]
    {P : Measure Ω} {Z : ℕ → Ω → ℝ × X}

/-- Joint equality in distribution of the whole sequence, rather than
just the law of each break. -/
theorem map_eq_map_gammaBreak {m : ℝ≥0} (hm : 0 < m)
    (hz : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hl : ∀ i, P.map (Z i) = (betaMeasure 1 m).prod H) :
    P.map (fun ω i => Z i ω) =
      (Measure.infinitePi (fun _ : ℕ => gammaInnovation H m 1)).map
        (fun z i => (gammaBreak (z i),(z i).2.2)) := by
  let F := fun z : ℝ × ℝ × X => (gammaBreak z, z.2.2)
  have hf : Measurable F := measurable_gammaBreak.prodMk measurable_snd.snd
  have he (i) : P.map (Z i) = (gammaInnovation H m 1).map F := by
    rw [hl]
    simpa only [NNReal.coe_one] using
      (map_gammaBreak_eq_prod_betaMeasure (H := H) hm (show (0 : ℝ≥0) < 1 from zero_lt_one)).symm
  rw [hi.map_fun_eq_infinitePi_map hz, Measure.infinitePi_map_pi _ (f := fun _ => F) (fun _ => hf)]
  simp_rw [he]

/-- The supplied sequence of independent beta breaks and independent atoms
generates the stated process law on countably additive probabilities. -/
theorem map_streamDraw_eq_gammaStickLaw {m : ℝ≥0} (hm : 0 < m)
    (hz : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hl : ∀ i, P.map (Z i) = (betaMeasure 1 m).prod H) :
    P.map (fun ω => streamDraw Prod.fst Prod.snd (fun i => Z i ω)) = gammaStickLaw H m := by
  let F := fun z : ℝ × ℝ × X => (gammaBreak z, z.2.2)
  have hf : Measurable F := measurable_gammaBreak.prodMk measurable_snd.snd
  have hT : Measurable (fun z : ℕ → ℝ × ℝ × X => fun i => F (z i)) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hd : Measurable (streamDraw (Prod.fst : ℝ × X → ℝ) Prod.snd) :=
    measurable_streamDraw measurable_fst measurable_snd
  change P.map (streamDraw Prod.fst Prod.snd ∘ (fun ω i => Z i ω)) = _
  rw [← Measure.map_map hd (Measurable.of_eval hz), map_eq_map_gammaBreak hm hz hi hl,
    Measure.map_map hd hT]
  rfl

/-- Theorem 4.12 for arbitrary input probability spaces. The measure
version is explicit and its countable-atom representation holds a.s. -/
theorem sethuraman_stick_breaking (hα : α univ ≠ 0) (hH : H = (α univ)⁻¹ • α)
    (hz : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hl : ∀ i, P.map (Z i) = (betaMeasure 1 (α.real univ)).prod H) :
    ∃ (D : ProbabilityMeasure (ProbabilityMeasure X)),
      IsDirichletProcess α (D : Measure _) ∧
      P.map (fun ω => streamDraw Prod.fst Prod.snd (fun i => Z i ω)) = (D : Measure _) ∧
      ∀ᵐ ω ∂P, (streamDraw Prod.fst Prod.snd (fun i => Z i ω) : Measure X) =
        atomicSeries (fun i => (Z i ω).2) (stickMass (fun i => (Z i ω).1)) := by
  let m := (α univ).toNNReal
  have hm : 0 < m := ENNReal.toNNReal_pos hα (measure_ne_top _ _)
  have hl' (i) : P.map (Z i) = (betaMeasure 1 m).prod H := hl i
  refine ⟨⟨gammaStickLaw H m, inferInstance⟩, isDirichletProcess_gammaStickLaw hα hH,
    map_streamDraw_eq_gammaStickLaw hm hz hi hl', ?_⟩
  let A := {z : ℕ → ℝ × X | (∑' i, stickMass (fun k => (z k).1) i) = 1}
  have hA : MeasurableSet A := by
    apply measurableSet_eq_fun _ measurable_const
    apply Measurable.tsum
    intro i
    exact (measurable_pi_apply i).comp (measurable_stickMass.comp
      (Measurable.of_eval (fun k => (measurable_pi_apply k).fst)))
  have he : ∀ᵐ z ∂P.map (fun ω i => Z i ω), z ∈ A := by
    rw [map_eq_map_gammaBreak hm hz hi hl']
    have hv := gammaBreak_support (H := H) hm (show (0 : ℝ≥0) < 1 from zero_lt_one)
    have hT : Measurable (fun z : ℕ → ℝ × ℝ × X => fun i => (gammaBreak (z i),(z i).2.2)) := by
      apply Measurable.of_eval
      intro i
      exact (measurable_gammaBreak.prodMk measurable_snd.snd).comp (measurable_pi_apply i)
    rw [ae_map_iff hT.aemeasurable (p := fun z => z ∈ A) hA]
    have hh := ae_tsum_stickMass_eq_one (η := gammaInnovation H m 1) (u := gammaBreak)
      measurable_gammaBreak (hv.mono fun _ h => ⟨h.1.1,h.1.2.le⟩)
    filter_upwards [hh] with z h
    exact h
  filter_upwards [ae_of_ae_map (Measurable.of_eval hz).aemeasurable he] with ω hω
  exact seriesDraw_coe (fun i => (Z i ω).2) (w := stickMass (fun i => (Z i ω).1)) 0 hω

end NonparametricBayes
