/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.BetaLaplace
public import NonparametricBayes.Dirichlet.PosteriorMixture
public import Mathlib.Probability.Kernel.Representation

/-! # One prior draw and one auxiliary uniform for all posterior rows
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The zero base uses a zero weight without defining a zero-mass Dirichlet process.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped unitInterval

abbrev Draw := ProbabilityMeasure ℝ
abbrev Augmented (Ω : Type*) := (Draw × Ω) × I

def simulation {Ω : Type*} [MeasurableSpace Ω] (D : Measure Draw) (P : Measure Ω) :=
  (D.prod P).prod (volume : Measure I)

def mixed {Ω : Type*} (B : Ω → Draw) (V : I → ℝ) (z : Augmented Ω) :=
  convexDraw ((z.1.1,B z.1.2),V z.2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure Draw} [IsProbabilityMeasure D] {α : Measure ℝ} [IsFiniteMeasure α]
    {n : ℕ} {x : Fin n → ℝ} {B : Ω → Draw} {V : I → ℝ}

theorem isProbabilityMeasure_simulation : IsProbabilityMeasure (simulation D P) := by
  unfold simulation
  infer_instance

theorem measurePreserving_fst_snd :
    MeasurePreserving (fun z : Augmented Ω => z.1.2) (simulation D P) P :=
  measurePreserving_snd.comp (measurePreserving_fst (μ := D.prod P) (ν := (volume : Measure I)))

theorem measurePreserving_last_proj : MeasurePreserving (fun z : Augmented Ω => z.2)
    (simulation D P) (volume : Measure I) :=
  measurePreserving_snd

theorem measurePreserving_mixed (h : IsDirichletProcess α D)
    (i : Fin n) (hb : MeasurePreserving B P (bayesianBootstrap x i))
    (hv : MeasurePreserving V (volume : Measure I) (betaMeasure (α.real univ) n))
    {Q : Measure Draw} [IsProbabilityMeasure Q]
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q) :
    MeasurePreserving (mixed B V) (simulation D P) Q := by
  have ha : 0 < α.real univ := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  have hn := Nat.zero_lt_of_lt i.isLt
  have := isProbabilityMeasureBeta ha (by positivity : 0 < (n:ℝ))
  have hj := ((MeasurePreserving.id D).prod hb).prod hv
  rw [h.weightedUpdate_eq_bootstrap_mixture x i hq,Fintype.card_fin]
  exact ⟨measurable_convexDraw.comp hj.measurable,
    (Measure.map_map measurable_convexDraw hj.measurable).symm.trans
      (congrArg (fun m => m.map convexDraw) hj.map_eq)⟩

omit [MeasurableSpace Ω] in
theorem mixed_zero (B : Ω → Draw) :
    mixed B (fun _ => 0) = fun z : Augmented Ω => B z.1.2 := by
  funext z
  apply Subtype.ext
  change (convexDraw ((z.1.1,B z.1.2),0) : Measure ℝ) = _
  rw [convexDraw_coe _ _ (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)]
  simp

end NonparametricBayes.KieferCoupling
