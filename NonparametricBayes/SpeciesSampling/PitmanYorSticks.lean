/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.DivergentBreaks
public import NonparametricBayes.Dirichlet.AtomicSeries

/-! # Allocation by two-parameter beta sticks
GV (2017), Theorem 14.33, pp. 465–466. We use the full infinite
parameter range, including negative concentration when the discount
is positive. This establishes allocation and defines a random measure.
Identification of the size-biased order is separate.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace NonparametricBayes
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → Ω → ℝ} {σ M : ℝ}

/-- Independent beta sticks with varying shapes and a harmonic or larger
mean share exhaust the unit mass. -/
theorem ae_hasSum_beta_sticks_harmonic (hm : ∀ i, Measurable (V i)) (hi : iIndepFun V P)
    {a b : ℕ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hl : ∀ i, P.map (V i) = betaMeasure (a i) (b i))
    {d : ℝ} (hd : 0 < d) (he : ∀ i : ℕ, d / ((i : ℝ)+1) ≤ a i / (a i+b i)) :
    ∀ᵐ ω ∂P, HasSum (stickWeight (fun i => V i ω)) 1 := by
  apply ae_hasSum_stickWeight_of_harmonic hm hi (fun i => beta_break_mem (hm i) (hl i)) hd
  intro i
  rw [beta_break_mean_eq (ha i) (hb i) (hm i) (hl i)]
  exact he i

/-- The expected break fraction is bounded below uniformly in the
coordinate by a constant times the harmonic sequence. -/
theorem pitmanYor_harmonic_le (hs : σ ∈ Ico 0 1) (hM : -σ < M) (i : ℕ) :
    (1-σ)/(1+M+σ)/((i : ℝ)+1) ≤ (1-σ)/((1-σ)+(M+((i : ℝ)+1)*σ)) := by
  have hn := Nat.cast_nonneg (α := ℝ) i
  have hp : 0 < M + ((i : ℝ)+1)*σ := by nlinarith [mul_nonneg hn hs.1]
  rw [div_div]
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr hs.2.le) (by linarith [hs.2])
  nlinarith [mul_nonneg hn (show 0 ≤ 1+M by linarith [hs.2]),hs.1]

theorem ae_hasSum_pitmanYor_exhaustion (hs : σ ∈ Ico 0 1) (hM : -σ < M)
    (hm : ∀ i, Measurable (V i)) (hi : iIndepFun V P)
    (hl : ∀ i : ℕ, P.map (V i) = betaMeasure (1-σ) (M+((i : ℝ)+1)*σ)) :
    ∀ᵐ ω ∂P, HasSum (stickWeight (fun i => V i ω)) 1 := by
  have ha : 0 < 1-σ := sub_pos.mpr hs.2
  have hb (i : ℕ) : 0 < M + ((i : ℝ)+1)*σ := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hs.1]
  exact ae_hasSum_beta_sticks_harmonic hm hi (fun _ => ha) hb hl
    (div_pos ha (by linarith : 0 < 1+M+σ)) (pitmanYor_harmonic_le hs hM)

/-- The sample-space representation of the measure. Locations need not
be independent for normalization. -/
theorem exists_pitmanYor_series (hs : σ ∈ Ico 0 1) (hM : -σ < M)
    (hm : ∀ i, Measurable (V i)) (hi : iIndepFun V P)
    (hl : ∀ i : ℕ, P.map (V i) = betaMeasure (1-σ) (M+((i : ℝ)+1)*σ))
    (x : Ω → ℕ → X) (hx : Measurable x) :
    ∃ R : Ω → ProbabilityMeasure X, Measurable R ∧
      ∀ᵐ ω ∂P, (R ω : Measure X) = atomicSeries (x ω) (stickMass (fun i => V i ω)) := by
  refine ⟨_, measurable_seriesDraw hx (measurable_stickMass.comp (Measurable.of_eval hm)) 0, ?_⟩
  have hv := ae_all_iff.mpr (fun i => beta_break_mem (hm i) (hl i))
  filter_upwards [hv, ae_hasSum_pitmanYor_exhaustion hs hM hm hi hl] with ω hw hh
  exact seriesDraw_coe (x ω) _ (tsum_stickMass_eq_one hw hh)

end NonparametricBayes
