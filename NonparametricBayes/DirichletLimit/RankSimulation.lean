/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.RankCoupling
public import NonparametricBayes.DirichletLimit.ConditionalSimulation

/-! # Transport every rank coupling to the same Kiefer process
Ray and van der Vaart, EJS 15 (2021), Theorem 3, pp. 2228–2229. A single independent uniform is enough to realize all the rowwise conditional laws.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped unitInterval

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} {K : UnitTime × ℝ≥0 → Ω → ℝ}

theorem exists_transfer_ranks {X : Ω → Rank n → ℝ} {Y : Ω' → Rank n → ℝ}
    {Z : Ω' → Fin n → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hz : MeasurePreserving Z Q (uniformLaw n)) (hl : P.map X = Q.map Y)
    (ht : tracks Q Y Z) :
    ∃ f : Ω × I → Fin n → ℝ,
      MeasurePreserving f (P.prod (volume : Measure I)) (uniformLaw n) ∧
        tracks (P.prod (volume : Measure I)) (fun z => X z.1) f := by
  obtain ⟨f,hf,he⟩ := exists_simulate_pair hx hy hz.measurable hl
  have hm : Measurable (fun z : Ω × I => (X z.1,f z)) := (hx.comp measurable_fst).prodMk hf
  have hn := hy.prodMk hz.measurable
  refine ⟨f,⟨hf,?_⟩,?_⟩
  · have hp := congrArg (fun μ => Measure.map Prod.snd μ) he
    rw [Measure.map_map measurable_snd hm,Measure.map_map measurable_snd hn] at hp
    exact hp.trans hz.map_eq
  intro x
  have hp := congrArg (fun μ => μ (crossing n (rankPrice n x))) he
  rw [Measure.map_apply hm (measurableSet_crossing _ _),
    Measure.map_apply hn (measurableSet_crossing _ _)] at hp
  exact hp.trans_le (ht x)

omit [IsProbabilityMeasure P] in
theorem slice_measurable (hk : ContinuousKiefer P K) (n : ℕ) : Measurable (slice K n) :=
  Measurable.of_eval fun _ => hk.1 _

theorem exists_rank_simulator (hk : ContinuousKiefer P K) (hn : 0 < n) :
    ∃ f : Ω × I → Fin n → ℝ,
      MeasurePreserving f (P.prod (volume : Measure I)) (uniformLaw n) ∧
        tracks (P.prod (volume : Measure I)) (fun z => slice K n z.1) f := by
  obtain ⟨Ω',m,Q,p,g,hQ,hp,hg,hc,ht⟩ := exists_arbitrary_grid hn
  have h := slice_measurable hk n
  exact exists_transfer_ranks h hg hp (centered_equal_eq h hg (centered_slice hk hn) hc) ht

theorem exists_common_ranks (hk : ContinuousKiefer P K) :
    ∃ f : ∀ n : ℕ, Ω × I → Fin n → ℝ,
      ∀ n : ℕ, 0 < n →
      MeasurePreserving (f n) (P.prod (volume : Measure I)) (uniformLaw n) ∧
        tracks (P.prod (volume : Measure I)) (fun z => slice K n z.1) (f n) := by
  have he (n : ℕ) : ∃ f : Ω × I → Fin n → ℝ, 0 < n →
      MeasurePreserving f (P.prod (volume : Measure I)) (uniformLaw n) ∧
        tracks (P.prod (volume : Measure I)) (fun z => slice K n z.1) f := by
    by_cases hn : 0 < n
    · obtain ⟨f,hf⟩ := exists_rank_simulator hk hn
      exact ⟨f,fun _ => hf⟩
    exact ⟨fun _ _ => 0,fun h => (hn h).elim⟩
  choose f hf using he
  exact ⟨f,hf⟩

end NonparametricBayes.KieferCoupling
