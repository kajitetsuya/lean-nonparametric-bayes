/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.Coupling
public import Mathlib.Probability.StrongLaw

/-! # Pathwise log-likelihood and KL support
GV (2017), Theorems 6.16–6.17, pp. 138–140. Truth need only be absolutely
continuous with respect to the fixed comparison law.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {X Θ : Type*} [MeasurableSpace X]

/-- The canonical sample of length n, including the empty sample. -/
def prefixSample (n : ℕ) (ω : ℕ → X) : Fin n → X := fun i => ω i

/-- The normalized log-likelihood converges to KL for a single alternative.
A simultaneous exceptional set over an uncountable model is not asserted. -/
theorem ae_tendsto_llr_sampleLaw_div {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    (hk : FiniteKL P Q) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n : ℕ => llr (sampleLaw P n) (sampleLaw Q n) (prefixSample n ω) / n)
        atTop (𝓝 (kl P Q).toReal) := by
  let μ := Measure.infinitePi (fun _ : ℕ => P)
  let f := fun i : ℕ => fun ω : ℕ → X => llr P Q (ω i)
  have he (i : ℕ) : MeasurePreserving (Function.eval i) μ P :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => P) i
  have hi : iIndepFun (fun i : ℕ => fun ω : ℕ → X => ω i) μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
    unfold μ
    congr 1
    funext i
    exact (he i).map_eq.symm
  have hind : iIndepFun f μ := hi.comp (fun _ => llr P Q) (fun _ => measurable_llr _ _)
  have hf (i) : IdentDistrib (f i) (llr P Q) μ P := by
    refine ⟨((measurable_llr _ _).comp (he i).measurable).aemeasurable,
      (measurable_llr _ _).aemeasurable, ?_⟩
    change μ.map (llr P Q ∘ Function.eval i) = _
    rw [← Measure.map_map (measurable_llr _ _) (he i).measurable, (he i).map_eq]
  have h0 : Integrable (f 0) μ :=
    (he 0).integrable_comp_of_integrable (finiteKL_integrable_llr hk)
  have hl := strong_law_ae_real f h0 (fun _ _ hij => hind.indepFun hij)
    (fun i => (hf i).trans (hf 0).symm)
  have hll : ∀ᵐ ω ∂μ, ∀ n, llr (sampleLaw P n) (sampleLaw Q n) (prefixSample n ω) =
      ∑ i ∈ Finset.range n, f i ω := by
    refine ae_all_iff.mpr fun n => ?_
    have h :=
        llr_pi_ae_eq_sum (P := fun _ : Fin n => P) (Q := fun _ => Q)
          (fun _ => absolutelyContinuous_finiteKL hk)
    filter_upwards [(measurePreserving_prefix P n).quasiMeasurePreserving.ae h] with ω hω
    rw [Finset.sum_range]
    exact hω
  rw [kl_toReal_eq_integral_llr P Q hk, ← (hf 0).integral_eq]
  filter_upwards [hl, hll] with ω hl' he'
  exact hl'.congr' (.of_forall fun n => congrArg (fun z : ℝ => z / n) (he' n).symm)

/-- An eventual pointwise lower bound for the measurable kernel derivative.
The sampling laws can vary outside the fixed parameter. -/
theorem ae_eventually_ofReal_exp_neg_le_ratio [MeasurableSpace Θ]
    [∀ n : ℕ, MeasurableSpace.CountableOrCountablyGenerated Θ (Fin n → X)]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {K : ∀ n : ℕ, Kernel Θ (Fin n → X)} [∀ n, IsMarkovKernel (K n)]
    (θ : Θ) (hK : ∀ n, K n θ = sampleLaw Q n)
    (hk : FiniteKL P Q) {u : ℝ} (hu : (kl P Q).toReal < u) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n*u))) ≤ ratio (sampleLaw P n) (K n) (prefixSample n ω) θ := by
  have hr : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P), ∀ n : ℕ,
      Real.exp (-llr (sampleLaw P n) (sampleLaw Q n) (prefixSample n ω)) =
        (ratio (sampleLaw P n) (K n) (prefixSample n ω) θ).toReal := by
    refine ae_all_iff.mpr fun n => ?_
    have ha : sampleLaw P n ≪ sampleLaw Q n :=
      absolutelyContinuous_pi (P := fun _ : Fin n => P) (Q := fun _ => Q)
        (fun _ => absolutelyContinuous_finiteKL hk)
    apply (measurePreserving_prefix P n).quasiMeasurePreserving.ae
      (p := fun x => Real.exp (-llr (sampleLaw P n) (sampleLaw Q n) x) =
        (ratio (sampleLaw P n) (K n) x θ).toReal)
    filter_upwards [exp_neg_llr ha, ratio_ae (sampleLaw P n) (K n) θ] with x hx he
    rw [hK n] at he
    rw [he]
    exact hx
  filter_upwards [hr, ae_tendsto_llr_sampleLaw_div hk] with ω hω hl
  filter_upwards [hl.eventually (gt_mem_nhds hu), eventually_gt_atTop 0] with n hn hpos
  have hn' := (div_lt_iff₀ (by exact_mod_cast hpos : (0:ℝ) < n)).mp hn
  apply ENNReal.ofReal_le_of_le_toReal
  rw [← hω n]
  exact Real.exp_le_exp.mpr (by linarith)

end NonparametricBayes
