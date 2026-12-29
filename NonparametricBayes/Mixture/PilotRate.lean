/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.PilotApproximation
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # A rate theorem for supported smoothing approximations
GV (2017), Lemma 9.11, pp. 243–244. The retained set may depend
on the scale in any way satisfying the tail requirement. No
uniform integrable envelope on the target zero set is needed.
-/
@[expose] public section
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

def SupportedApproximation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k : ℝ → X → X → ℝ) (p : X → ℝ) (E : ℝ → Set X) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∃ q : X → ℝ, IsUnitDensity μ q ∧ (∀ x ∉ E s, q x = 0) ∧
      √(hellingerSq (profileLaw μ p) (profileLaw μ (smoothProfile μ (k s) q))).toReal ≤ C*s^β

theorem eventually_power_budget_lt {β : ℝ} (hb : 0 < β) (A : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), A*s^(2*β) < 1/2 := by
  have he : Tendsto (fun s : ℝ => A*s^(2*β)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_rpow (by positivity : 2*β ≠ 0),mul_zero] using
      ((continuous_rpow_const (by positivity : 0 ≤ 2*β)).tendsto 0).const_mul A
  exact (he.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num))

theorem Extrapolates.supportedApproximation_rate {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {m : ℕ} {v w : Fin (m+1) → ℝ}
    {k : ℝ → X → X → ℝ} {p L : X → ℝ} {E : ℝ → Set X} {β W A D T : ℝ}
    (hw : Extrapolates m v w) (hW : W = ∑ i, |w i|) (hb : 0 < β)
    (hp : IsUnitDensity μ p) (hi : Integrable (fun x => (L x/p x)^2) (profileLaw μ p))
    (hD : 0 ≤ D) (hT : 0 ≤ T)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), SmoothingDensity μ (k s) ∧ MeasurableSet (E s) ∧
      (∫ x in (E s)ᶜ, p x ∂μ) ≤ T*s^(2*β) ∧
      ∃ f : Fin (m+1) → X → ℝ, (∀ i, IsUnitDensity μ (f i)) ∧
        (∀ i, RelativeChange μ p (f i) (1/(2*(1+W))) (D*s^(2*β))) ∧
        (∀ i, RelativeChange μ p (smoothProfile μ (k s) (f i)) (1/2) (D*s^(2*β))) ∧
        ∀ᵐ y ∂μ, 0 < p y → ∃ a : Fin (m+1) → ℝ, a 0 = p y ∧
          ∀ i, |smoothProfile μ (k s) (f i) y-∑ j, a j*(s*v i)^j.val| ≤ A*s^β*L y) :
    SupportedApproximation μ k p E β := by
  let Z := ∫ x, p x*(L x/p x)^2 ∂μ
  let B := 4*((W*A)^2*Z+(1+2*W)*((m+1:ℝ)*D)+2*T)
  have hZ : 0 ≤ Z := integral_nonneg_of_ae (hp.2.1.mono fun _ hx => mul_nonneg hx (sq_nonneg _))
  have hw' : 0 ≤ W := hW.symm ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨√(B+1),by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin,
    eventually_power_budget_lt hb ((1+W)*((m+1:ℝ)*D)+2*T)] with s hs hs' hm
  have hpos : 0 < s := hs'
  obtain ⟨hk,hE,ht,f,hf,h₁,h₂,he⟩ := hs
  obtain ⟨q,hq,hu,hc⟩ := hw.exists_approximate hW hk hp hi hf h₁ h₂ he hE ht (by linarith)
  refine ⟨q,hq,hu,?_⟩
  have ht' : s^(2*β) = (s^β)^2 := by
    rw [mul_comm (2:ℝ),rpow_mul hpos.le,rpow_two]
  have hcost : 4*((W*(A*s^β))^2*Z+(1+2*W)*((m+1:ℝ)*(D*s^(2*β)))+2*(T*s^(2*β))) =
      B*(s^β)^2 := by rw [ht'];unfold B;ring
  rw [hcost] at hc
  apply (sqrt_le_iff).mpr
  rw [mul_pow,sq_sqrt (by positivity)]
  refine ⟨by positivity,(ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans ?_⟩
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end NonparametricBayes
