/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SeriesWitness
public import NonparametricBayes.Variational.EntropyTransfer

/-! # Random series with independent nuisance parameters
GV (2017), Theorem 10.21, pp. 291–292. The one-step
hypotheses use the approximating dimension for prior mass
and a distinct truncation for the entropy and the tail.
All dimensions and the basis can change with the experiment.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

/-- The hypotheses of the contraction theorem for finite random series at one sample size: the
prior on dimensions and coefficients, the approximation of the truth, the tail bounds, and the
sieve entropy. -/
def SeriesRow {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (Z V : Type*) [MeasurableSpace Z]
    (P : Measure X) (K : Kernel Θ X) (prior : Measure Θ)
    (S : Set Θ) (loss : Θ → ℝ) (r t v b c : ℝ) : Prop :=
  ∃ (p : ℕ → ℝ≥0∞) (Q : ∀ j, Measure (Fin j → ℝ)) (G : Measure Z)
    (g : ∀ j, (Fin j → ℝ) → V) (f : V → Z → Θ)
    (T U : Set Z) (truth : V) (d : V → V → ℝ)
    (k : ℕ) (center : Fin k → ℝ) (ε ρ : ℝ)
    (J : ℕ) (M δ D η h w : ℝ) (a : Z → Z → ℝ) (e : Θ → Θ → ℝ),
    (∑' j, p j) = 1 ∧ (∀ j, IsProbabilityMeasure (Q j)) ∧ IsProbabilityMeasure G ∧
    (∀ j, Measurable (Function.uncurry (emitSeries g f j))) ∧
    prior = seriesMixture p Q G (emitSeries g f) ∧ S = seriesSieve (emitSeries g f) J M T ∧
    0 ≤ ε ∧ 0 < ρ ∧ d truth (g k center) ≤ ε ∧
    (∀ y, d truth (g k y) ≤ d truth (g k center)+ρ*√(squareError y center)) ∧
    (∀ z, d truth z ≤ 2*ε → ∀ u ∈ U, kl P (K (f z u)) ≤ ENNReal.ofReal t) ∧
    layerDecay t ≤ p k*(Q k (seriesBall center (ε/ρ))*G U) ∧
    dimensionTail p J ≤ layerDecay (b*t+2) ∧
    (∀ j ≤ J, Q j (seriesCube 0 M)ᶜ ≤ layerDecay (b*t+2)) ∧
    G Tᶜ ≤ layerDecay (b*t+2) ∧
    0 < δ ∧ √(J:ℝ)*δ ≤ D ∧ HasCells T a η h ∧
    (J+1:ℝ)*(binCount M δ:ℝ)^J*exp h ≤ exp v ∧
    (∀ j ≤ J, ∀ x y : Fin j → ℝ, ∀ z ∈ T, ∀ u ∈ T,
      (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      √(squareError x y) ≤ D → a z u ≤ η → e (f (g j x) z) (f (g j y) u) ≤ w) ∧
    SieveTests P K S loss e w r v c

theorem SeriesRow.bounds {X Θ Z V : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [MeasurableSpace Z]
    {P : Measure X} {K : Kernel Θ X} {prior : Measure Θ}
    {S : Set Θ} {loss : Θ → ℝ} {r t v b c : ℝ}
    (h : SeriesRow Z V P K prior S loss r t v b c)
    (hw : MeasurableSet (closedKlWitness P K t)) (hs : MeasurableSet S) :
    layerDecay t ≤ prior (closedKlWitness P K t) ∧ prior Sᶜ ≤ layerDecay (b*t) ∧
      ∃ (e : Θ → Θ → ℝ) (w : ℝ), HasCells S e w v ∧ SieveTests P K S loss e w r v c := by
  obtain ⟨p,Q,G,g,f,T,U,truth,d,k,x,ε,ρ,J,M,δ,D,η,h₀,w,a,e,
    hp,hQ,hG,hf,rfl,rfl,he,hr,ha,hl,hk,hm,hpJ,hqt,hgt,hd,hD,hn,hC,hstat,hT⟩ := h
  refine ⟨le_series_witness hf hw d truth x U hr ha hl hk he hm,?_,e,w,?_,hT⟩
  · exact (measure_seriesMixture_compl_le_dimensionTail hp hf hs (Subset.refl _) hqt).trans
      (add_le_layerDecay hpJ le_rfl hgt)
  exact hasCells_seriesSieve hd hn hC hstat hD

theorem finite_series_contraction {ι : Type*} {l : Filter ι}
    {X Θ Z V : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)] [∀ i, MeasurableSpace (Z i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {prior : ∀ i, Measure (Θ i)} [∀ i, IsProbabilityMeasure (prior i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    (hR : ∀ i, IsPosterior (prior i) (K i) (R i))
    {d : ∀ i, Θ i → ℝ} (hd : ∀ i, Measurable (d i))
    {S : ∀ i, Set (Θ i)} (hs : ∀ i, MeasurableSet (S i))
    {r t v b : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hr : ∀ᶠ i in l, 0 < r i) (ht : Tendsto t l atTop)
    (hb : Tendsto b l atTop) (hv : ∀ᶠ i in l, t i ≤ v i)
    (h : ∀ᶠ i in l, SeriesRow (Z i) (V i) (P i) (K i) (prior i) (S i)
      (d i) (r i) (t i) (v i) (b i) c)
    (M : ι → ℝ) (hm : Tendsto M l atTop) :
    Tendsto (fun i => ∫⁻ x, R i x {θ | M i*r i < d i θ} ∂P i) l (𝓝 0) := by
  have hw : ∀ᶠ i in l, MeasurableSet (closedKlWitness (P i) (K i) (t i)) :=
    .of_forall fun i => measurableSet_le
      (kernel_klDiv_measurable (Kernel.const (Θ i) (P i)) (K i)) measurable_const
  have hh := (h.and hw).mono fun i hi => hi.1.bounds hi.2 (hs i)
  refine tendsto_cell_sieve (W := fun i => closedKlWitness (P i) (K i) (t i))
    hR hd hs hc hr ht hb hv ?_ (hh.mono fun _ hi => hi.2.1)
    (hh.mono fun _ hi => hi.2.2) M hm
  filter_upwards [hh,hw,ht.eventually (eventually_ge_atTop 0)] with i hi hwi hti
  exact ⟨hwi,hi.1,fun _ => finiteKL_and_toReal_kl_le hti⟩

end NonparametricBayes
