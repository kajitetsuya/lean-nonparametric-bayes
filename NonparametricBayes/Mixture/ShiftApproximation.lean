/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.ScaleChange

/-! # Supported mixtures for a family of translation kernels
GV (2017), Lemmas 9.10–9.11, pp. 242–244. The distributional
input is a composition rule at finitely many bandwidths.
Relative moment bounds are needed only at positive base points.
-/
@[expose] public section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] [AddCommGroup X] [Module ℝ X]
    [MeasurableAdd₂ X] [MeasurableNeg X] [MeasurableConstSMul ℝ X]
    {μ ν : Measure X} [SigmaFinite μ] [Measure.IsAddRightInvariant μ]
    [IsProbabilityMeasure ν] {p L : X → ℝ} {β δ : ℝ} {m : ℕ}

theorem supportedApproximation_shift
    (hp : IsUnitDensity μ p) (hn : ∀ x, 0 ≤ p x) (hb : 0 < β) (hd : 0 < δ)
    (hL : ∀ x, 0 ≤ L x) (hi : Integrable (fun x => (L x/p x)^2) (profileLaw μ p))
    (ht : DirectionalTaylor ν p L m β δ) (hr : ShiftControl μ ν p (2*β) δ)
    {v u : Fin (m+1) → ℝ} {A : ℝ} (ha : 0 < A)
    (hv : Function.Injective v) (hv' : ∀ i, v i ∈ Icc 0 A) (hu : ∀ i, u i ∈ Icc 0 A)
    {k : ℝ → X → X → ℝ} {E : ℝ → Set X} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), SmoothingDensity μ (k s) ∧ MeasurableSet (E s) ∧
      (∫ x in (E s)ᶜ, p x ∂μ) ≤ T*s^(2*β) ∧
      ∀ i, shiftAverage ν (fun z => (s*v i) • z) p =ᵐ[μ]
        smoothProfile μ (k s) (shiftAverage ν (fun z => (s*u i) • z) p)) :
    SupportedApproximation μ k p E β := by
  obtain ⟨w,hw⟩ := exists_extrapolation hv
  let W := ∑ i, |w i|
  have hw' : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let η := 1/(2*(1+W))
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/2 := one_div_le_one_div_of_le zero_lt_two (by linarith)
  obtain ⟨D,hD,hh⟩ := hr.exists_relativeChange_shiftAverage hp hn (by positivity) he he' ha.le
  obtain ⟨C,hC,hc⟩ := ht.exists_average hp.1
  refine hw.supportedApproximation_rate (A := C*A^β) (W := W) rfl hb hp hi hD hT ?_
  have hsmall : ∀ᶠ s in 𝓝[>] (0:ℝ), s < δ/A :=
    (eventually_lt_nhds (div_pos hd ha)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h,hsmall,self_mem_nhdsWithin] with s hs hs₀ hs₁
  have hpos : 0 < s := hs₁
  have hbd := ((lt_div_iff₀ ha).mp hs₀).le
  obtain ⟨hk,hE,hcost,hq⟩ := hs
  refine ⟨hk,hE,hcost,fun i => shiftAverage ν (fun z => (s*u i) • z) p,
    fun _ => hp.shift (measurable_const_smul _) hn,
    fun i => hh s hpos hbd _ (hu i),fun i => ?_,?_⟩
  · exact (hh s hpos hbd _ (hv' i)).weaken hn (hq i) he' le_rfl
  filter_upwards [ae_all_iff.mpr hq] with y hy
  intro hp'
  obtain ⟨a,ha₀,he₀⟩ := hc y hp'
  refine ⟨a,ha₀,fun i => ?_⟩
  have h₁ := mul_nonneg hpos.le (hv' i).1
  have h₂ := (mul_le_mul_of_nonneg_left (hv' i).2 hpos.le).trans hbd
  rw [← hy i]
  refine (he₀ (s*v i) (by rwa [abs_of_nonneg h₁])).trans ?_
  rw [abs_of_nonneg h₁,mul_rpow hpos.le (hv' i).1]
  refine mul_le_mul_of_nonneg_right ?_ (hL y)
  rw [mul_comm (s^β),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (hv' i).1 (hv' i).2 hb.le) hC) (by positivity)

end NonparametricBayes
