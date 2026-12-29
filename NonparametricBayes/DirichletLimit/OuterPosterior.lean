/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.EnvelopeCenter

/-! # Posterior outer tests at both centerings
GV (2017), Theorem 12.2, pp. 364–365. Every bounded Lipschitz test can
be bracketed on the actual simulation space. The posterior
process does not need a measurable map into a function space.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.BridgeLimit

variable {X U I : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {α : Measure X} [IsFiniteMeasure α] {D Q : Measure (ProbabilityMeasure X)}
    [IsProbabilityMeasure D] [IsProbabilityMeasure Q] {P : Measure U} [IsProbabilityMeasure P]
    {B : U → ProbabilityMeasure X} {n : ℕ} {G : X → ℝ} {f : I → X → ℝ}

/-- The process `√n * (p (f i) - c i)` for a probability measure `p`. -/
def fluctuation (n : ℕ) (f : I → X → ℝ) (c : I → ℝ) (p : ProbabilityMeasure X) (i : I) :=
  √(n:ℝ)*(atMeasure (f i) p-c i)

/-- The centering of the process: the posterior mean if `posterior` is true, and the empirical
mean otherwise. -/
def shifted (Q : Measure (ProbabilityMeasure X)) (x : Fin n → X)
    (f : I → X → ℝ) (posterior : Bool) (i : I) :=
  if posterior then center Q (f i) else empirical (f i) x

/-- The envelope error of the coupling, scaled by `2 * √n`. -/
def penalty (α : Measure X) (D : Measure (ProbabilityMeasure X)) (G : X → ℝ) (x : Fin n → X) :=
  2*√(n:ℝ)*charge α D G x

theorem charge_nonneg (α : Measure X) (D : Measure (ProbabilityMeasure X))
    (x : Fin n → X) (hp : ∀ z, 0 ≤ G z) : 0 ≤ charge α D G x := by
  have he : 0 ≤ center D G := integral_nonneg (atMeasure_nonneg hp)
  have hh : 0 ≤ empirical G x := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => hp _)
  unfold charge allowance
  have h₀ : 0 ≤ α.real univ := measureReal_nonneg
  positivity

theorem sandwich_augment (h : IsDirichletProcess α D)
    {x : Fin n → X} {i : Fin n} (hb : MeasurePreserving B P (bayesianBootstrap x i))
    (hq : IsDirichletProcess (α + ∑ j, Measure.dirac (x j)) Q)
    (hg : Measurable G) (hi : Integrable G α) (hp : ∀ z, 0 ≤ G z)
    (hf : ∀ j, Measurable (f j)) (hF : ∀ j z, |f j z| ≤ G z)
    {φ : (I → ℝ) → ℝ} (ht : LipschitzTest φ)
    (hφ : AEMeasurable (fun u => φ (fluctuation n f (fun j => empirical (f j) x) (B u))) P)
    {m r : ℝ}
    (ha : |(∫ u, φ (fluctuation n f (fun j => empirical (f j) x) (B u)) ∂P)-m| ≤ r)
    (a : Bool) :
    Sandwich (augment D P (α.real univ) n)
      (fun z => φ (fluctuation n f (shifted Q x f a) (lifted B z)))
      m (r+penalty α D G x) := by
  let M := augment D P (α.real univ) n
  let Y := fun z : Input X U => fluctuation n f (fun j => empirical (f j) x) (B z.1.2)
  let H := fun z : Input X U => √(n:ℝ)*(perturb G B z+charge α D G x)
  have hn := Nat.zero_lt_of_lt i.isLt
  have hα : 0 < α.real univ := ENNReal.toReal_pos h.1 (measure_ne_top _ _)
  have hβ := isProbabilityMeasureBeta hα (by positivity : 0 < (n:ℝ))
  have hm : IsProbabilityMeasure M := isProbabilityMeasure_augment hα hn
  have hm' : MeasurePreserving (fun z : Input X U => z.1.2) M P :=
    measurePreserving_snd.comp (measurePreserving_fst (μ := D.prod P)
      (ν := betaMeasure (α.real univ) n))
  have he : Integrable (fun z => φ (Y z)) M :=
    hm'.integrable_comp_of_integrable (Integrable.of_bound hφ.aestronglyMeasurable 1
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs];exact ht.1 _))
  have h₁ : |(∫ z, φ (Y z) ∂M)-m| ≤ r := by
    have hv : AEMeasurable (fun u => φ (fluctuation n f (fun j => empirical (f j) x) (B u)))
        (M.map (fun z : Input X U => z.1.2)) := by rw [hm'.map_eq];exact hφ
    have hh := integral_map hm'.measurable.aemeasurable hv.aestronglyMeasurable
    rw [hm'.map_eq] at hh
    exact (congrArg (fun t : ℝ => |t-m|) hh.symm).trans_le ha
  have h₂ : Integrable (perturb G B) M ∧ (∫ z, perturb G B z ∂M) = charge α D G x :=
    integrable_perturb_and_integral_augment_eq_allowance h hb hg hi hp
  have hh : Integrable H M := (h₂.1.add (integrable_const _)).const_mul _
  have h₃ : (∫ z, H z ∂M) = penalty α D G x := by
    unfold H penalty
    rw [integral_const_mul,integral_add h₂.1 (integrable_const _),
      integral_const,probReal_univ,one_smul,h₂.2]
    ring
  rw [← h₃]
  refine process_sandwich ht he hh ?_ h₁
  have hc := charge_nonneg α D x hp
  filter_upwards [ae_perturb_nonneg_and_abs_atMeasure_le_perturb h hb hg hi hp] with z hz
  refine ⟨mul_nonneg (sqrt_nonneg _) (add_nonneg hz.1 hc),fun j => ?_⟩
  have hu : |shifted Q x f a j-empirical (f j) x| ≤ charge α D G x := by
    cases a
    · simpa [shifted] using hc
    exact abs_center_le_charge h hn hq hi (hf j) (hF j)
  unfold Y H fluctuation
  rw [← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have hd := hz.2 (f j) (hf j) (hF j)
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hd hu)

end NonparametricBayes.BridgeLimit
