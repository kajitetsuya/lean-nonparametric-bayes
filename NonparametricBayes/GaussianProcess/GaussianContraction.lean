/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.GaussianBands
public import NonparametricBayes.Contraction.BandContraction

/-! # Regression contraction with known noise variance
GV (2017), Theorem 8.26, p. 212. The norm is the empirical
root-mean-square norm in standard deviations. The theorem also
allows the common variance to vary across rows and the reference
mean vector to be outside the model.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

theorem gaussian_regression_contraction {I : Type*} {L : Filter I}
    {J : I → Type*} [∀ i, Fintype (J i)] {Y Θ : I → Type*}
    [∀ i, MeasurableSpace (Θ i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsFiniteMeasure (π i)]
    {K : ∀ i, Kernel (Θ i) (J i → ℝ)} [∀ i, IsMarkovKernel (K i)]
    {R : ∀ i, Kernel (J i → ℝ) (Θ i)} [∀ i, IsMarkovKernel (R i)]
    (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    (m : ∀ i, J i → ℝ) (q : ∀ i, Θ i → J i → ℝ)
    (u : ∀ i, Y i → J i → ℝ) (v : I → ℝ≥0) (hv : ∀ i, v i ≠ 0)
    (hK : ∀ i θ, K i θ = normalProduct (q i θ) (fun _ => v i))
    (hd : ∀ i, Measurable (fun θ => designDistance (m i) (q i θ) (v i)))
    (S W : ∀ i, Set (Θ i)) (hs : ∀ i, MeasurableSet (S i))
    {r : I → ℝ} {b : ℝ} (hb : 0 < b)
    (hr : ∀ᶠ i in L, 0 < r i) (ht : ∀ᶠ i in L, b ≤ Fintype.card (J i)*(r i)^2)
    {j₀ : ℕ} (hj : 1 ≤ j₀)
    (hw : ∀ᶠ i in L, MeasurableSet (W i) ∧ 0 < π i (W i) ∧
      ∀ θ ∈ W i, designDistance (m i) (q i θ) (v i) ≤ r i)
    (hm : ∀ᶠ i in L, ∀ j : ℕ, j₀ ≤ j →
      π i (band (S i) (fun θ => designDistance (m i) (q i θ) (v i)) (j*r i)) ≤
        π i (W i) * ENNReal.ofReal (Real.exp (Fintype.card (J i)*(r i)^2*j^2/16)))
    (hn : ∀ᶠ i in L, ∀ s > r i, ∃ F : Finset (Y i),
      (F.card:ℝ) ≤ Real.exp (Fintype.card (J i)*(r i)^2) ∧
      StrictNet {θ ∈ S i | designDistance (m i) (q i θ) (v i) < 2*s}
        (fun y θ => designDistance (u i y) (q i θ) (v i)) (s/2) F)
    {δ : I → ℝ≥0∞} (hδ : Tendsto δ L (𝓝 0))
    (hoff : ∀ᶠ i in L, π i (S i)ᶜ ≤
      ENNReal.ofReal (Real.exp (-(2*(Fintype.card (J i)*(r i)^2)))) * π i (W i) * δ i) :
    Contracts L (fun i => normalProduct (m i) (fun _ => v i)) R
      (fun i θ => ENNReal.ofReal (designDistance (m i) (q i θ) (v i)))
      (fun i => ENNReal.ofReal (r i)) := by
  let P := fun i => normalProduct (m i) (fun _ => v i)
  let t := fun i => Fintype.card (J i)*(r i)^2
  have hinfo : ∀ᶠ i in L, ∀ θ ∈ W i, ∃ h : Hellinger.FiniteKL (P i) (K i θ),
      (Hellinger.kl (P i) (K i θ)).toReal ≤ t i ∧
      Hellinger.centeredLogMoment (P i) (K i θ) 2 h ≤
        ENNReal.ofReal ((Real.sqrt (t i))^(2:ℝ)) := by
    filter_upwards [hw] with i hi
    intro θ hθ
    unfold Hellinger.centeredLogMoment
    rw [hK]
    exact exists_normal_design_witness _ _ (hv i) (hi.2.2 θ hθ)
  have he : Rejects L P R (fun i => (S i)ᶜ) := by
    refine rejects_of_moment_ratio hR hδ (W := W) (k := fun _ => 2) (t := t) ?_
    filter_upwards [ht,hw,hinfo,hoff] with i hi hw' hz hu
    exact ⟨hb.le.trans hi,by norm_num,hw'.1,hw'.2.1,hz,hu⟩
  refine contracts_of_band_costs hR _ hd S hs he (by norm_num : (0:ℝ)<1/144)
    hb hr ht j₀ ?_
  filter_upwards [hw,hinfo,hm,hn,hr] with i hw' hi hm' hn' hr'
  refine ⟨W i,hw'.1,hw'.2.1,?_,gaussian_band_costs (m i) (hv i) (q i) (u i)
    (fun θ _ => hK i θ) hr' hj hn' hm'⟩
  intro θ hθ
  obtain ⟨hf,hk,_⟩ := hi θ hθ
  exact ⟨hf,hk⟩

end NonparametricBayes
