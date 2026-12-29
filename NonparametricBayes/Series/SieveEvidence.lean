/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.BandContraction
public import NonparametricBayes.Contraction.BandGeometry

/-! # Separate KL thickness and testing scales for sieve priors
GV (2017), Theorem 10.21, pp. 291–292, using Theorems
8.19–8.20, p. 207. Only a KL bound enters the witness. Sieve
escape is measured on the smaller prior scale, independently
of entropy at the testing scale.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

theorem exponential_residual_le {t b : ℝ} {w u : ℝ≥0∞}
    (hw : layerDecay t ≤ w) (hu : u ≤ layerDecay (b*t)) :
    u ≤ ENNReal.ofReal (Real.exp (-((b-2)*t))) * w * layerDecay t := by
  apply hu.trans
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl hw) le_rfl)
  unfold layerDecay
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_add,← Real.exp_add,show -((b-2)*t)+ -t+ -t = -(b*t) by ring]

theorem sieve_mass_charge_le {w : ℝ≥0∞} {t v c : ℝ}
    (hw : layerDecay t ≤ w) (ht : t ≤ v) (hv : 0 ≤ v)
    (j : ℕ) (hj : 1 ≤ 3*c*(j:ℝ)^2) :
    1 ≤ w * ENNReal.ofReal (Real.exp (3*c*v*j^2)) := by
  refine le_trans ?_ (mul_le_mul' hw le_rfl)
  rw [layerDecay,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (by
    linarith [mul_le_mul_of_nonneg_left hj hv]))

variable {ι : Type*} {l : Filter ι} {X Θ : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    [∀ i, MeasurableSpace.CountableOrCountablyGenerated (Θ i) (X i)]
    {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    {K : ∀ i, Kernel (Θ i) (X i)} [∀ i, IsMarkovKernel (K i)]
    {π : ∀ i, Measure (Θ i)} [∀ i, IsProbabilityMeasure (π i)]
    {R : ∀ i, Kernel (X i) (Θ i)} [∀ i, IsMarkovKernel (R i)]

theorem contracts_global_sieve (hR : ∀ i, IsPosterior (π i) (K i) (R i))
    {d : ∀ i, Θ i → ℝ} (hd : ∀ i, Measurable (d i))
    {S : ∀ i, Set (Θ i)} (hs : ∀ i, MeasurableSet (S i))
    {r t v b : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hr : ∀ᶠ i in l, 0 < r i) (ht : Tendsto t l atTop)
    (hb : Tendsto b l atTop) (hv : ∀ᶠ i in l, t i ≤ v i)
    {W : ∀ i, Set (Θ i)}
    (hw : ∀ᶠ i in l, MeasurableSet (W i) ∧ layerDecay (t i) ≤ π i (W i) ∧
      ∀ θ ∈ W i, FiniteKL (P i) (K i θ) ∧ (kl (P i) (K i θ)).toReal ≤ t i)
    (hu : ∀ᶠ i in l, π i (S i)ᶜ ≤ layerDecay (b i*t i))
    (hT : ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j →
      HasTestCover (P i) (K i) (band (S i) (d i) (j*r i)) (v i) (6*c*v i*j^2)) :
    Contracts l P R (fun i θ => ENNReal.ofReal (d i θ)) (fun i => ENNReal.ofReal (r i)) := by
  have hh (t : ℝ) : 0 < layerDecay t := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hz : Tendsto (fun i => layerDecay (t i)) l (𝓝 0) := by
    simpa [layerDecay,Function.comp_def] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  have hoff : Rejects l P R (fun i => (S i)ᶜ) := by
    have hb' : Tendsto (fun i => b i-2) l atTop := by
      refine tendsto_atTop.2 fun a => ?_
      filter_upwards [hb.eventually (eventually_ge_atTop (a+2))] with i hi
      linarith
    refine rejects_of_kl_ratio hR hz (t := t) (W := W) hb' ?_
    filter_upwards [hw,hu,ht.eventually (eventually_ge_atTop 0)] with i hi hi' hti
    obtain ⟨hW,hp,hk⟩ := hi
    exact ⟨hti,hW,(hh _).trans_le hp,hk,exponential_residual_le hp hi'⟩
  have hJ := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨J,hj⟩ := eventually_atTop.1 ((hJ.const_mul_atTop (by positivity : 0 < 3*c)).eventually
    (eventually_ge_atTop 1))
  have hv' := (ht.eventually (eventually_ge_atTop 1)).and hv
  refine contracts_of_band_costs hR d hd S hs hoff hc zero_lt_one hr
    (hv'.mono fun i hi => hi.1.trans hi.2) (max 1 J) ?_
  filter_upwards [hw,hv',hT] with i hi hvi htest
  obtain ⟨hW,hp,hk⟩ := hi
  refine ⟨W i,hW,(hh _).trans_le hp,fun θ hθ => ⟨(hk θ hθ).1,(hk θ hθ).2.trans hvi.2⟩,
    bandCosts_of_symmetric (fun j hj' => htest j ((le_max_left _ _).trans hj')) ?_⟩
  exact fun j hj' => prob_le_one.trans (sieve_mass_charge_le hp hvi.2
    (zero_le_one.trans (hvi.1.trans hvi.2)) j (hj j ((le_max_right _ _).trans hj')))

end NonparametricBayes
