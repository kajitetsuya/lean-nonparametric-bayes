/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.JointBound

/-! # A common product-space bound for both prior corrections
GV (2017), Theorem 12.2, pp. 364–365, The change of center and the independent prior draw are charged to the same envelope.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.OuterTest

open BridgeLimit
attribute [local instance] isProbabilityMeasure_exponentials
abbrev Noise (X : Type*) [MeasurableSpace X] (n : ℕ) := Input X (Fin n → ℝ)
variable {X I : Type*} [MeasurableSpace X] {α : Measure X} [IsFiniteMeasure α]
    {D Q : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] [IsProbabilityMeasure Q]
    {G : X → ℝ} {f : I → X → ℝ} {n : ℕ}

def correction (α : Measure X) (D : Measure (ProbabilityMeasure X)) (G : X → ℝ)
    (x : Fin n → X) (z : Noise X n) :=
  √(n:ℝ)*((atMeasure G z.1.1+
    (∑ j, (z.1.2 j / ∑ k, z.1.2 k)*G (x j)))*z.2+charge α D G x)

theorem correction_measurable {Ω : Type*} [MeasurableSpace Ω] {x : Ω → Fin n → X}
    {z : Ω → Noise X n} (α : Measure X) (D : Measure (ProbabilityMeasure X))
    (hg : Measurable G) (hx : Measurable x) (hz : Measurable z) :
    Measurable fun ω => correction α D G (x ω) (z ω) := by
  have hp : Measurable (fun ω => atMeasure G (z ω).1.1) :=
    (measurable_atMeasure hg).comp hz.fst.fst
  unfold correction charge allowance empirical
  fun_prop

theorem measurePreserving_snd_fst (h : IsDirichletProcess α D) (hn : 0 < n) :
    MeasurePreserving (fun z : Noise X n => z.1.2)
      (posteriorSpace D (α.real univ) n) (exponentials n) := by
  have ha : 0 < α.real univ := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  have := isProbabilityMeasureBeta ha (by positivity : 0 < (n:ℝ))
  exact measurePreserving_snd.comp (measurePreserving_fst (μ := D.prod (exponentials n))
    (ν := betaMeasure (α.real univ) n))

theorem isProbabilityMeasure_posteriorSpace (h : IsDirichletProcess α D) (hn : 0 < n) :
    IsProbabilityMeasure (posteriorSpace D (α.real univ) n) :=
  isProbabilityMeasure_augment (ENNReal.toReal_pos h.1 (measure_ne_top _ _)) hn

theorem correction_mean (h : IsDirichletProcess α D) (i : Fin n) (x : Fin n → X)
    (hg : Measurable G) (hi : Integrable G α) (hp : ∀ z, 0 ≤ G z) :
    Integrable (correction α D G x) (posteriorSpace D (α.real univ) n) ∧
      (∫ z, correction α D G x z ∂posteriorSpace D (α.real univ) n) = penalty α D G x := by
  let M := posteriorSpace D (α.real univ) n
  let B := weighted x i
  have hn := Nat.zero_lt_of_lt i.isLt
  have : IsProbabilityMeasure M := isProbabilityMeasure_posteriorSpace h hn
  have he : correction α D G x =ᵐ[M] fun z => √(n:ℝ)*(perturb G B z+charge α D G x) := by
    filter_upwards [(measurePreserving_snd_fst h hn).quasiMeasurePreserving.ae
      (ae_simultaneous_pos x i)] with z hz
    rw [correction,perturb,show B = weighted x i from rfl,hz.2 _ hg]
  have hj : Integrable (perturb G B) M ∧ (∫ z, perturb G B z ∂M) = charge α D G x :=
    integrable_perturb_and_integral_augment_eq_allowance h (measurePreserving_weighted x i) hg hi hp
  have hk : Integrable (fun z => √(n:ℝ)*(perturb G B z+charge α D G x)) M :=
    (hj.1.add (integrable_const _)).const_mul _
  refine ⟨hk.congr he.symm,?_⟩
  change (∫ z, correction α D G x z ∂M) = _
  rw [integral_congr_ae he,integral_const_mul,integral_add hj.1 (integrable_const _),
    hj.2,integral_const,probReal_univ,one_smul,penalty]
  ring

end NonparametricBayes.OuterTest
