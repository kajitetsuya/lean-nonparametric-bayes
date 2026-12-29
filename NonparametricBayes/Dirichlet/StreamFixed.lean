/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.StreamDraw
public import NonparametricBayes.Posterior.AffineLaw

/-! # Fixed points from independent innovation streams
GV (2017), Theorem 4.12, p. 72. The affine recursion holds in law for
any jointly distributed locations and breaks within one innovation.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {η : Measure Ω} [IsProbabilityMeasure η] {u c : Ω → ℝ} {a : Ω → X}

theorem partitionVector_eq {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [DecidableEq I] {f : X → I} (hf : Measurable f) {p q : ProbabilityMeasure X}
    {x : X} {b : ℝ} (hb : b ∈ Icc 0 1)
    (he : (p : Measure X) = ENNReal.ofReal b • Measure.dirac x +
      ENNReal.ofReal (1-b) • (q : Measure X)) :
    partitionVector f p =
      (1-b) • partitionVector f q + fun i => if i = f x then b else 0 := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, partitionVector, he, Measure.real,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hb.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hb.2), add_comm,
    Measure.dirac_apply' _ (hf (measurableSet_singleton i))]
  by_cases h : f x = i
  · subst i
    simp [partitionVector, Measure.real]
  simp [h, Ne.symm h, partitionVector, Measure.real]

theorem isAtomicFixed_map_streamDraw (hu : Measurable u) (ha : Measurable a)
    (hv : ∀ᵐ ω ∂η, u ω ∈ Ioc 0 1) (hc : Measurable c) (he : ∀ᵐ ω ∂η, c ω = 1 - u ω) :
    IsAtomicFixed ((Measure.infinitePi (fun _ : ℕ => η)).map (streamDraw u a)) η c u a := by
  classical
  intro I _ _ _ _ f hf
  let P := Measure.infinitePi (fun _ : ℕ => η)
  let T := partitionVector f ∘ streamDraw u a
  have ht : Measurable T := (measurable_partitionVector hf).comp (measurable_streamDraw hu ha)
  let S := fun z : ℕ → Ω => (T (fun k => z (k+1)), z 0)
  have hs : Measurable S := (ht.comp (Measurable.of_eval fun i =>
    measurable_pi_apply (i+1))).prodMk (measurable_pi_apply 0)
  let F := fun z : (I → ℝ) × Ω => c z.2 • z.1 + fun i => if i = f (a z.2) then u z.2 else 0
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    have hB : MeasurableSet {z : (I → ℝ) × Ω | i = f (a z.2)} := by
      simpa only [Set.preimage, Function.comp_apply, mem_singleton_iff, eq_comm] using
        (hf.comp (ha.comp measurable_snd)) (measurableSet_singleton i)
    change Measurable (fun z : (I → ℝ) × Ω => c z.2 * z.1 i + if i = f (a z.2) then u z.2 else 0)
    exact ((hc.comp measurable_snd).mul ((measurable_pi_apply i).comp measurable_fst)).add
      (Measurable.ite hB (hu.comp measurable_snd) measurable_const)
  have h₀ : ∀ᵐ ω ∂P.map (fun z => z 0), c ω = 1 - u ω := by
    rw [show P.map (fun z => z 0) = η from Measure.infinitePi_map_eval _ _]
    exact he
  rw [Measure.map_map (measurable_partitionVector hf) (measurable_streamDraw hu ha)]
  change ((P.map T).prod η).map F = P.map T
  rw [← show P.map S = _ from map_infinitePi_eq η ht, Measure.map_map hF hs]
  apply Measure.map_congr
  filter_upwards
      [ae_streamDraw_split_mem_Ioc hu hv a, ae_of_ae_map (measurable_pi_apply 0).aemeasurable h₀]
    with z hz hcz
  change c (z 0) • T (fun k => z (k+1)) + (fun i => if i = f (a (z 0)) then u (z 0) else 0) = T z
  rw [hcz]
  exact (partitionVector_eq hf ⟨hz.1.1.le,hz.1.2⟩ hz.2).symm

end NonparametricBayes
