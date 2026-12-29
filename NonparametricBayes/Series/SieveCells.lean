/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SieveEvidence
public import NonparametricBayes.Series.ExpectedContraction

/-! # Global cell entropy with a KL-only witness
GV (2017), Theorem 10.21, pp. 291–292. For each tested
band recenter in the intersection of the cell with the band.
The sets used to describe the cells may be nonmeasurable.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

variable {X Θ : Type*} [MeasurableSpace X]

def SieveTests (P : Measure X) (K : Θ → Measure X) (S : Set Θ) (d : Θ → ℝ)
    (e : Θ → Θ → ℝ) (w r v c : ℝ) :=
  ∀ j : ℕ, 1 ≤ j → ∀ x ∈ S, j*r < d x →
    Testable P K {z | z ∈ S ∧ e x z ≤ w}
      (layerDecay (6*c*v*j^2)) (layerDecay (6*c*v*j^2))

theorem SieveTests.hasTestCover_band {P : Measure X} {K : Θ → Measure X} {S : Set Θ}
    {d : Θ → ℝ} {e : Θ → Θ → ℝ} {w r v c : ℝ}
    (h : SieveTests P K S d e w r v c) (hc : HasCells S e w v)
    (j : ℕ) (hj : 1 ≤ j) :
    HasTestCover P K (NonparametricBayes.band S d (j*r)) v (6*c*v*j^2) := by
  obtain ⟨N,U,hN,hu,hd⟩ := hc
  refine ⟨N,U,hN,fun x hx => hu _ hx.1,?_⟩
  intro i
  by_cases he : (NonparametricBayes.band S d (j*r) ∩ U i).Nonempty
  · obtain ⟨x,hx,hi⟩ := he
    obtain ⟨φ,hm,hb,hα,hβ⟩ := h j hj x hx.1 hx.2.1
    exact ⟨φ,hm,hb,hα,fun z hz => hβ z ⟨hz.1.1,hd i x ⟨hx.1,hi⟩ z ⟨hz.1.1,hz.2⟩⟩⟩
  exact ⟨0,measurable_const,fun _ => bot_le,by simp,
    fun z hz => (he ⟨z,hz⟩).elim⟩

variable {ι : Type*} {l : Filter ι} {Ω Δ : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (Δ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Δ i) (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {K : ∀ i, Kernel (Δ i) (Ω i)} [∀ i, IsMarkovKernel (K i)]
    {π : ∀ i, Measure (Δ i)} [∀ i, IsProbabilityMeasure (π i)]
    {R : ∀ i, Kernel (Ω i) (Δ i)} [∀ i, IsMarkovKernel (R i)]

open Hellinger

theorem tendsto_cell_sieve (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    {d : ∀ i, Δ i → ℝ} (hd : ∀ i, Measurable (d i))
    {S W : ∀ i, Set (Δ i)} (hs : ∀ i, MeasurableSet (S i))
    {r t v b : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hr : ∀ᶠ i in l, 0 < r i) (ht : Tendsto t l atTop)
    (hb : Tendsto b l atTop) (hv : ∀ᶠ i in l, t i ≤ v i)
    (hw : ∀ᶠ i in l, MeasurableSet (W i) ∧ layerDecay (t i) ≤ π i (W i) ∧
      ∀ θ ∈ W i, FiniteKL (P i) (K i θ) ∧ (kl (P i) (K i θ)).toReal ≤ t i)
    (hu : ∀ᶠ i in l, π i (S i)ᶜ ≤ layerDecay (b i*t i))
    (hC : ∀ᶠ i in l, ∃ (e : Δ i → Δ i → ℝ) (w : ℝ),
      HasCells (S i) e w (v i) ∧ SieveTests (P i) (K i) (S i) (d i) e w (r i) (v i) c)
    (M : ι → ℝ) (hm : Tendsto M l atTop) :
    Tendsto (fun i => ∫⁻ x, R i x {θ | M i*r i < d i θ} ∂P i) l (𝓝 0) := by
  refine (contracts_global_sieve hR hd hs hc hr ht hb hv hw hu ?_).tendsto_mean M hm
  filter_upwards [hC] with i hi
  obtain ⟨_,_,hh,hT⟩ := hi
  exact hT.hasTestCover_band hh

end NonparametricBayes
