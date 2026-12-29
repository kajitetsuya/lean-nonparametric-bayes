/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SeriesMixture
public import NonparametricBayes.Series.SieveCells

/-! # A single approximating representation suffices
GV (2017), Theorem 10.21, pp. 291–292. Only the
conditional coefficient law at the approximating dimension
and center pays for the witness. A separate approximation
radius controls the nuisance contribution.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology
namespace NonparametricBayes
open Hellinger

variable {Θ Z V X : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] [MeasurableSpace X]

/-- The parameters whose Kullback–Leibler divergence from `P` is at most `t`. -/
def closedKlWitness (P : Measure X) (K : Kernel Θ X) (t : ℝ) :=
  {θ | kl P (K θ) ≤ ENNReal.ofReal t}

theorem finiteKL_and_toReal_kl_le {P : Measure X} {K : Kernel Θ X} {t : ℝ} (ht : 0 ≤ t)
    {θ : Θ} (h : θ ∈ closedKlWitness P K t) :
    FiniteKL P (K θ) ∧ (kl P (K θ)).toReal ≤ t :=
  ⟨lt_of_le_of_lt h ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal ht)⟩

def emitSeries (g : ∀ j, (Fin j → ℝ) → V) (f : V → Z → Θ)
    (j : ℕ) (x : Fin j → ℝ) (z : Z) := f (g j x) z

theorem le_series_witness {p : ℕ → ℝ≥0∞} {Q : ∀ j, Measure (Fin j → ℝ)} {G : Measure Z}
    [SFinite G] {g : ∀ j, (Fin j → ℝ) → V} {f : V → Z → Θ}
    (hf : ∀ j, Measurable (Function.uncurry (emitSeries g f j)))
    {P : Measure X} {K : Kernel Θ X} {j : ℕ} {t ε ρ : ℝ}
    (hW : MeasurableSet (closedKlWitness P K t))
    (d : V → V → ℝ) (truth : V) (x : Fin j → ℝ) (T : Set Z)
    (he : 0 < ρ) (ha : d truth (g j x) ≤ ε)
    (hl : ∀ y, d truth (g j y) ≤ d truth (g j x)+ρ*√(squareError y x))
    (hk : ∀ v, d truth v ≤ 2*ε → ∀ z ∈ T, kl P (K (f v z)) ≤ ENNReal.ofReal t)
    (hε : 0 ≤ ε)
    (hp : layerDecay t ≤ p j*(Q j (seriesBall x (ε/ρ))*G T)) :
    layerDecay t ≤ seriesMixture p Q G (emitSeries g f) (closedKlWitness P K t) := by
  refine hp.trans (measure_mul_measure_le_measure_seriesMixture hf hW ?_)
  intro y hy z hz
  have hh := sqrt_le_iff.mpr ⟨div_nonneg hε he.le,show squareError y x ≤ (ε/ρ)^2 from hy⟩
  have ht := mul_le_mul_of_nonneg_left hh he.le
  rw [mul_div_cancel₀ _ he.ne'] at ht
  exact hk _ (by linarith [hl y]) z hz

theorem series_mass_cost_le {α β γ t : ℝ} {w q g : ℝ≥0∞}
    (ha : layerDecay α ≤ w) (hb : layerDecay β ≤ q) (hc : layerDecay γ ≤ g)
    (ht : α+β+γ ≤ t) : layerDecay t ≤ w*(q*g) := by
  refine le_trans ?_ (mul_le_mul' ha (mul_le_mul' hb hc))
  unfold layerDecay
  rw [← ENNReal.ofReal_mul (exp_pos (-β)).le,
    ← ENNReal.ofReal_mul (exp_pos (-α)).le,← exp_add,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

theorem add_le_layerDecay {u v w : ℝ≥0∞} {t : ℝ}
    (hu : u ≤ layerDecay (t+2)) (hv : v ≤ layerDecay (t+2)) (hw : w ≤ layerDecay (t+2)) :
    u+(v+w) ≤ layerDecay t := by
  refine (add_le_add hu (add_le_add hv hw)).trans ?_
  unfold layerDecay
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,
    ← ENNReal.ofReal_add (exp_pos _).le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos (-(t+2))).le
  rw [← exp_add,show -(t+2)+2 = -t by ring] at he
  linarith

end NonparametricBayes
