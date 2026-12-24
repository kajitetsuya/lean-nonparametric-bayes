/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.NoiseComposition
public import NonparametricBayes.Mixture.GaussianNoise
public import NonparametricBayes.Mixture.ShiftApproximation

/-! # Supported mixtures with spherical Gaussian noise
GV (2017), Lemma 9.11, pp. 241–244. The scale factors for the
input profiles are chosen so that the added Gaussian noise gives
distinct output scales from two through m+2.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace NonparametricBayes

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def gaussianSmoother (s : ℝ) : X → X → ℝ :=
  noiseDensity volume ((stdGaussian X).map (s • ·))

theorem gaussianSmoother_density {s : ℝ} (hs : 0 < s) :
    SmoothingDensity volume (gaussianSmoother s : X → X → ℝ) := by
  have h : IsProbabilityMeasure ((stdGaussian X).map (s • ·)) :=
    ⟨by rw [Measure.map_apply (measurable_const_smul s) MeasurableSet.univ,
      preimage_univ,measure_univ]⟩
  exact noiseDensity_smoothing (stdGaussian_scaled_ac X hs.ne')

theorem gaussianSmoother_profile {s : ℝ} (hs : 0 < s) {p : X → ℝ} (hp : Measurable p)
    (x : X) : smoothProfile volume (gaussianSmoother s) p x =
      ∫ z, p (x-s • z) ∂stdGaussian X := by
  rw [gaussianSmoother,smoothProfile_noise_map (measurable_const_smul s)
    (stdGaussian_scaled_ac X hs.ne') hp,shiftAverage]
  have hm := (LinearIsometryEquiv.neg ℝ (E := X)).continuous.measurable
  have h := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := X))
  have he : Measurable (fun z => p (x+s • z)) := hp.comp
    (measurable_const.add (measurable_const_smul _))
  have hi := integral_map (μ := stdGaussian X) hm.aemeasurable he.aestronglyMeasurable
  rw [h] at hi
  refine hi.trans ?_
  change (∫ z, p (x+s • (-z)) ∂stdGaussian X) = _
  simp only [smul_neg,sub_eq_add_neg]

theorem gaussian_supported_approximation {p L : X → ℝ} {m : ℕ} {β δ T : ℝ}
    (hp : IsUnitDensity volume p) (hn : ∀ x, 0 ≤ p x) (hb : 0 < β) (hd : 0 < δ)
    (hL : ∀ x, 0 ≤ L x) (hi : Integrable (fun x => (L x/p x)^2) (profileLaw volume p))
    (ht : DirectionalTaylor (stdGaussian X) p L m β δ)
    (hr : ShiftControl volume (stdGaussian X) p (2*β) δ)
    {E : ℝ → Set X} (hT : 0 ≤ T)
    (h : ∀ᶠ s in 𝓝[>] (0:ℝ), MeasurableSet (E s) ∧ (∫ x in (E s)ᶜ, p x) ≤ T*s^(2*β)) :
    SupportedApproximation volume gaussianSmoother p E β := by
  let v := fun i : Fin (m+1) => (i.val:ℝ)+2
  let u := fun i => √(v i^2-1)
  have hv (i) : 1 ≤ v i := by unfold v;linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hv' (i) : v i ≤ (m:ℝ)+2 := by
    unfold v
    gcongr
    exact Nat.le_of_lt_succ i.isLt
  have he (i) : v i ^ 2 = 1+u i ^ 2 := by
    unfold u
    rw [sq_sqrt (by nlinarith [hv i])]
    ring
  have hu (i) : u i ≤ v i := le_of_sq_le_sq (by linarith [he i]) (zero_le_one.trans (hv i))
  refine supported_shift_approximation (v := v) (u := u) hp hn hb hd hL hi ht hr
    (by positivity : 0 < (m:ℝ)+2) ?_ (fun i => ⟨zero_le_one.trans (hv i),hv' i⟩)
    (fun i => ⟨sqrt_nonneg _,(hu i).trans (hv' i)⟩) hT ?_
  · intro i j hij
    apply Fin.ext
    exact_mod_cast add_right_cancel hij
  filter_upwards [h,self_mem_nhdsWithin] with s hs hs'
  have hpos : 0 < s := hs'
  exact ⟨gaussianSmoother_density hpos,hs.1,hs.2,fun i =>
    noiseDensity_compose hp hn (stdGaussian_scale_sum (he i)) (stdGaussian_scaled_ac X hpos.ne')⟩

end NonparametricBayes
