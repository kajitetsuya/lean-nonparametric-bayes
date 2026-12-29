/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.AllDataTail

/-! # A common posterior simulator with a uniform rank bound
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Every posterior row uses the same data-independent Kiefer process.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped unitInterval

abbrev Generator (Ω : Type) := ∀ n, (Fin n → ℝ) → Ω → Draw

/-- The generator `F` simulates every Dirichlet process posterior from one continuous Kiefer
process `K`. The approximation error has exponential tails uniformly in the data. -/
def Approximates {Ω : Type} [MeasurableSpace Ω] (α : Measure ℝ) [IsFiniteMeasure α]
    (P : Measure Ω) (K : UnitTime × ℝ≥0 → Ω → ℝ) (F : Generator Ω) : Prop :=
  ContinuousKiefer P K ∧ ∀ n, 0 < n →
    Measurable (Function.uncurry (F n)) ∧
    (∀ (x : Fin n → ℝ) (Q : Measure Draw) [IsProbabilityMeasure Q],
      IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q →
      MeasurePreserving (F n x) P Q) ∧
    ∀ y : ℝ, 0 < y → P {ω | ∃ (x : Fin n → ℝ) (t : ℝ),
      price (α.real univ) n y ≤ gap x (F n x ω) (slice K n ω) t} ≤
        ENNReal.ofReal (2*exp (-y))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : UnitTime × ℝ≥0 → Ω → ℝ}

theorem exists_posterior_simulation (hk : ContinuousKiefer P K) (α : Measure ℝ) [IsFiniteMeasure α]
    :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω')
      (W : UnitTime × ℝ≥0 → Ω' → ℝ) (F : Generator Ω'),
      IsProbabilityMeasure Q ∧ Approximates α Q W F := by
  obtain ⟨p,hp⟩ := exists_common_ranks hk
  obtain ⟨D,V,hD,hv⟩ := exists_mixing_law α
  let M := P.prod (volume : Measure I)
  let W := fun i (z : Augmented (Ω × I)) => K i z.1.2.1
  let F : Generator (Augmented (Ω × I)) := fun n =>
    Nat.casesOn (motive := fun k => (Fin k → ℝ) → Augmented (Ω × I) → Draw) n
      (fun _ _ => ⟨Measure.dirac 0,inferInstance⟩)
      (fun k => post ⟨0,Nat.succ_pos k⟩ (V (k+1)) (p (k+1)))
  have hm : IsProbabilityMeasure M := by unfold M;infer_instance
  have h₁ : MeasurePreserving Prod.fst M P := measurePreserving_fst
  refine ⟨Augmented (Ω × I),inferInstance,simulation D M,W,F,isProbabilityMeasure_simulation,
    hk.pull (h₁.comp measurePreserving_fst_snd),fun n hn => ?_⟩
  obtain ⟨hw,ht⟩ := hp n hn
  have hg : Measurable (fun z : Ω × I => slice K n z.1) :=
    (slice_measurable hk n).comp measurable_fst
  let i : Fin n := ⟨0,hn⟩
  have he : F n = post i (V n) (p n) := by
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ k => rfl
  rw [he]
  exact ⟨post_measurable i (hv n hn).1 hw.measurable,
    fun x _ _ hq => measurePreserving_post hv i hw x hq,
    fun _ hy => measure_simulation_le hv i hw hg ht hy⟩

end NonparametricBayes.KieferCoupling
