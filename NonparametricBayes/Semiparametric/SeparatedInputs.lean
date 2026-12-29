/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SliceInputs

/-! # Expected total variation under separate asymptotic assumptions
GV (2017), Theorems 12.8–9, pp. 371–376. Neither the prior nor the conditional score laws need to be Gaussian.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality

open scoped Topology

variable {J : Type*} {l : Filter J} {Ω X Y : J → Type*}
    [∀ j, MeasurableSpace (Ω j)] [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (Y j)]
    {θ c : ℝ} {s I : J → ℝ} {G : ∀ j, Ω j → ℝ} {A : J → Set ℝ}

/-- The scores `G j` are uniformly tight along `l`. -/
def TightScores (l : Filter J) (μ : ∀ j, Measure (Ω j)) (G : ∀ j, Ω j → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ U : ℝ, ∀ᶠ j in l, (μ j).real {x | ¬ |G j x| ≤ U} ≤ ε

theorem separated_bernstein_von_mises
    {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {Q : ∀ j, Kernel (Ω j) ℝ} [∀ j, IsMarkovKernel (Q j)]
    {π₀ : Measure ℝ} [IsFiniteMeasure π₀]
    {K : ∀ j, Kernel ℝ (X j)} [∀ j, IsMarkovKernel (K j)]
    {L : ∀ j, Ω j → ℝ × X j → ℝ≥0∞} {Λ : ∀ j, Measure (Y j)}
    {g : ∀ j, Ω j → Y j → ℝ≥0∞} {p : ℝ → ℝ} {V : Set ℝ}
    {M : ∀ j, Measure (ℝ × X j)} [∀ j, IsProbabilityMeasure (M j)]
    {S : ∀ j, Set (ℝ × X j)} {D : ∀ j, ℝ → Set (Y j)} {T : ∀ j, ℝ → X j → Y j}
    (hm : ∀ j, Measurable (G j)) (ht : TightScores l μ G)
    (hc : 0 < c) (hI : ∀ᶠ j in l, c ≤ I j) (hs : ∀ᶠ j in l, 0 < s j)
    (hA : ∀ j, MeasurableSet (A j)) (hS : ∀ j, MeasurableSet (S j))
    (hsma : Shrinks l A θ) (hbig : Exhausts l A θ s)
    (hp : Measurable p) (hp' : ContinuousAt p θ) (hp₀ : 0 < p θ) (hV : V ∈ 𝓝 θ)
    (hπ : π₀.restrict V = (volume.restrict V).withDensity (fun z => ENNReal.ofReal (p z)))
    (hvalid : Reliable l μ (fun j x => ValidRow π₀ (K j) (Q j x) (M j) (L j x) (Λ j) (g j x)))
    (hmass : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      1-t ≤ (weightedUpdate (π₀ ⊗ₘ K j) (L j x) (M j)).real (region (A j) (S j))))
    (himage : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      ImageMass (Λ j) (g j x) (D j) (A j) t))
    (hlan : ∀ t : ℝ, 0 < t → Reliable l μ (fun j x =>
      UniformLAN (K j) (S j) (T j) (L j x) (g j x) (A j) θ (s j) (I j) (G j x) t))
    (htransport : ∀ t : ℝ, 0 < t → ∀ᶠ j in l,
      UniformTransport (K j) (S j) (T j) (Λ j) (D j) (A j) θ (s j) t) :
    Tendsto (fun j => meanTV (μ j) (Q j) (comparison θ (s j) (I j) (hm j))) l (𝓝 0) := by
  refine semiparametric_bernstein_von_mises μ Q (fun _ => π₀) K L Λ g hm ?_
  intro ε he
  obtain ⟨U,hu⟩ := ht _ (half_pos he)
  refine ⟨c,U,hc,fun t ht => ?_⟩
  have ht' : 0 < t/3 := by positivity
  have hgood := hvalid.and ((hmass t ht).and ((himage t ht).and (hlan _ ht')))
  have hb := hgood.add_tight (F := fun j x => |G j x| ≤ U) he hu
  filter_upwards [hb,hI,hs,hsma.flat hp' hp₀ ht',hsma.eventually_density_eq hV hπ hA,
    hbig.eventually_measureReal_target_le hc hI hs U ht,htransport _ ht'] with j hj hi hp₁ hf hπ' hq
      hr
  refine (measureReal_mono ?_).trans hj
  intro x hn hh
  obtain ⟨⟨hv,hw,hD,hL⟩,hG⟩ := hh
  exact hn (slices_assemble hv hp hp₀ (hA j) (hS j) hp₁ ht hi hπ' hf hG (hq _ hG) hw hD hL hr)

end NonparametricBayes.LocalAsymptoticNormality
