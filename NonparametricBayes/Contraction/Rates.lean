/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Testing

/-!
# Contraction on varying experiments

GV (2017), Definition 8.1, pp. 192–193, and the testing method of Theorem 8.9,
pp. 197–198. Losses need no symmetry, separation, triangle inequality, or fixed target.
The experiment and the parameter space can change along an arbitrary filter.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes

variable {ι : Type*} {l : Filter ι} {X Θ : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]

/-- Posterior mass of a sequence of bad sets vanishes in sampling probability.
Events use outer measure, so enlarging to a measurable envelope is permitted. -/
def Rejects (l : Filter ι) (P : ∀ i, Measure (X i)) (Q : ∀ i, Kernel (X i) (Θ i))
    (A : ∀ i, Set (Θ i)) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → δ < ∞ →
    Tendsto (fun i => P i {x | δ ≤ Q i x (A i)}) l (𝓝 0)

/-- Contraction for a sequence of nonnegative losses. Use a distance from the truth
as loss to specialize to GV Definition 8.1. -/
def Contracts (l : Filter ι) (P : ∀ i, Measure (X i)) (Q : ∀ i, Kernel (X i) (Θ i))
    (loss : ∀ i, Θ i → ℝ≥0∞) (rate : ι → ℝ≥0∞) : Prop :=
  ∀ M : ι → ℝ, Tendsto M l atTop →
    Rejects l P Q (fun i => {θ | ENNReal.ofReal (M i) * rate i ≤ loss i θ})

variable {P : ∀ i, Measure (X i)} {Q : ∀ i, Kernel (X i) (Θ i)}
    {A B : ∀ i, Set (Θ i)}

/-- Transfer a rejection result to eventually smaller sets, even nonmeasurable ones. -/
theorem Rejects.mono (h : Rejects l P Q A) (hs : ∀ᶠ i in l, B i ⊆ A i) :
    Rejects l P Q B := by
  intro δ hδ ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h δ hδ ht)
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hs] with i hi
  exact measure_mono fun x hx => le_trans hx (measure_mono hi)

/-- The fixed multiplier criterion implies the diverging multiplier definition.
Only eventual positivity and finiteness of the rate are required. -/
theorem contracts_of_fixed {rate : ι → ℝ≥0∞} {loss : ∀ i, Θ i → ℝ≥0∞}
    {C : ℝ} (hr : ∀ᶠ i in l, rate i ∈ Ioo 0 ∞)
    (h : Rejects l P Q (fun i => {θ | ENNReal.ofReal C * rate i < loss i θ})) :
    Contracts l P Q loss rate := by
  intro M hM
  apply h.mono
  filter_upwards [hr, hM.eventually (eventually_gt_atTop (max C 0))] with i hi hmi
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_right C 0) hmi)).mpr
    (lt_of_le_of_lt (le_max_left C 0) hmi)
  exact fun θ hθ => lt_of_lt_of_le (ENNReal.mul_lt_mul_left hi.1.ne' hi.2.ne hlt) hθ

/-- Posterior expected bad mass implies rejection, for arbitrary sampling measures. -/
theorem rejects_of_mean (hs : ∀ i, MeasurableSet (A i))
    (hm : Tendsto (fun i => ∫⁻ x, Q i x (A i) ∂P i) l (𝓝 0)) :
    Rejects l P Q A := by
  intro δ hδ ht
  have hlim := ENNReal.Tendsto.mul hm (Or.inr (ENNReal.inv_ne_top.mpr hδ.ne'))
    (tendsto_const_nhds (x := δ⁻¹)) (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => bot_le) (.of_forall fun i => ?_)
  simpa only [div_eq_mul_inv] using
    (meas_ge_le_lintegral_div (μ := P i) ((Q i).measurable_coe (hs i)).aemeasurable
      hδ.ne' ht.ne)

/-- A testing theorem for general kernels defined by updating with arbitrary weights.
The prior-integrated miss charge can incorporate a sieve complement at full cost.
The exceptional-set probability, rejection charge, and scaled miss charge need
only vanish in aggregate. Compare GV Theorems 8.9 and 8.12. -/
theorem rejects_update_of_testing [∀ i, SFinite (P i)]
    (π : ∀ i, Measure (Θ i)) [∀ i, SFinite (π i)]
    (w : ∀ i, X i → Θ i → ℝ≥0∞) (hw : ∀ i, Measurable (Function.uncurry (w i)))
    (F : ∀ i, Kernel (X i) (Θ i)) [∀ i, IsMarkovKernel (F i)]
    (hs : ∀ i, MeasurableSet (A i))
    (a b : ∀ i, X i → ℝ≥0∞) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hab : ∀ i x, 1 ≤ a i x + b i x)
    (E : ∀ i, Set (X i)) (hE : ∀ i, MeasurableSet (E i))
    (z : ι → ℝ≥0∞) (hz : ∀ i, z i ≠ 0)
    (hgood : ∀ i x, x ∉ E i → z i ≤ ∫⁻ θ, w i x θ ∂π i)
    (hfin : ∀ i x, x ∉ E i → (∫⁻ θ, w i x θ ∂π i) < ∞)
    (herr : Tendsto (fun i => (∫⁻ x, a i x ∂P i) + P i (E i) +
      (z i)⁻¹ * ∫⁻ θ in A i, ∫⁻ x, b i x * w i x θ ∂P i ∂π i) l (𝓝 0)) :
    Rejects l P (fun i => updateKernel (π i) (w i) (hw i) (F i)) A := by
  apply rejects_of_mean hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
    (.of_forall fun _ => bot_le) (.of_forall fun i => ?_)
  exact expected_update_le (F i) (hw i) (hs i) (ha i) (hb i) (hab i) (hE i) (hz i)
    (hgood i) (hfin i)

/-- A summable mean bound implies almost sure rejection on a common data space,
without independence across stages. GV Definition 8.1, strong version. -/
theorem ae_tendsto_rejects_of_summable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hs : (∑' n, ∫⁻ x, f n x ∂μ) ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
  rw [← lintegral_tsum hf] at hs
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hf) hs] with x hx
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne

end NonparametricBayes
