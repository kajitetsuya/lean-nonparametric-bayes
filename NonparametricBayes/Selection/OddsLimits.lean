/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.ModelOdds
public import NonparametricBayes.Series.ExpectedContraction

/-! # Rejection of a model and its posterior odds
GV (2017), pp. 301–302. Probabilities are outer probabilities
throughout. Zero posterior masses and infinite odds are included.
The sample spaces and the model events can vary with the index.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

theorem odds_lower_mass {a b δ : ℝ≥0∞} (hab : a+b = 1) (ht : δ < ∞)
    (h : δ ≤ a/b) : δ/(1+δ) ≤ a := by
  have hb : b ≠ ∞ := (lt_of_le_of_lt (le_add_self.trans_eq hab) ENNReal.one_lt_top).ne
  have hu : δ*b ≤ a := by
    by_cases hz : b = 0
    · simp [hz]
    exact (ENNReal.le_div_iff_mul_le (.inl hz) (.inl hb)).mp h
  apply (ENNReal.div_le_iff (by simp) (by finiteness)).mpr
  rw [mul_add,mul_one,mul_comm a δ]
  calc
    δ = δ*b + δ*a := by rw [← mul_add,add_comm b,hab,mul_one]
    _ ≤ _ := add_le_add hu le_rfl

theorem odds_upper_compl {a b C : ℝ≥0∞} (hab : a+b = 1) (ht : C < ∞)
    (h : a/b ≤ C) : 1/(1+C) ≤ b := by
  have hb : b ≠ 0 := by
    intro he
    rw [he,add_zero] at hab
    rw [he,hab,ENNReal.div_zero one_ne_zero] at h
    exact ht.not_ge h
  have hf : b ≠ ∞ := (lt_of_le_of_lt (le_add_self.trans_eq hab) ENNReal.one_lt_top).ne
  have hu := (ENNReal.div_le_iff hb hf).mp h
  apply (ENNReal.div_le_iff (by simp) (by finiteness)).mpr
  rw [mul_add,mul_one,mul_comm b C,add_comm b]
  exact hab.ge.trans (add_le_add hu le_rfl)

variable {ι : Type*} {l : Filter ι} {X Θ : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Θ i)]
    {P : ∀ i, Measure (X i)} {R : ∀ i, Kernel (X i) (Θ i)}
    [∀ i, IsMarkovKernel (R i)] {A : ∀ i, Set (Θ i)}

/-- The posterior odds of the events `A` tend to zero in outer probability. -/
def OddsVanish (l : Filter ι) (P : ∀ i, Measure (X i)) (R : ∀ i, Kernel (X i) (Θ i))
    (A : ∀ i, Set (Θ i)) :=
  ∀ δ : ℝ≥0∞, 0 < δ → δ < ∞ → Tendsto
    (fun i => P i {x | δ ≤ posteriorOdds (R i) (A i) x}) l (𝓝 0)

/-- The posterior odds of the events `A` tend to infinity in outer probability. -/
def OddsDiverge (l : Filter ι) (P : ∀ i, Measure (X i)) (R : ∀ i, Kernel (X i) (Θ i))
    (A : ∀ i, Set (Θ i)) :=
  ∀ C : ℝ≥0∞, C < ∞ → Tendsto
    (fun i => P i {x | posteriorOdds (R i) (A i) x ≤ C}) l (𝓝 0)

theorem oddsVanish_iff (hm : ∀ i, MeasurableSet (A i)) :
    OddsVanish l P R A ↔ Rejects l P R A := by
  constructor
  · intro h δ hd ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h δ hd ht) (fun _ => bot_le) ?_
    intro i
    apply measure_mono
    intro x hx
    change δ ≤ R i x (A i) at hx
    change δ ≤ R i x (A i) / R i x (A i)ᶜ
    exact hx.trans ((div_one _).symm.le.trans (ENNReal.div_le_div_left prob_le_one _))
  intro h δ hd ht
  have hu : δ/(1+δ) ∈ Ioo (0:ℝ≥0∞) ∞ :=
    ⟨ENNReal.div_pos hd.ne' (by finiteness),ENNReal.div_lt_top ht.ne (by simp)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h _ hu.1 hu.2) (fun _ => bot_le) ?_
  exact fun i => measure_mono fun x hx =>
    odds_lower_mass ((measure_add_measure_compl (hm i)).trans measure_univ) ht hx

theorem oddsDiverge_iff (hm : ∀ i, MeasurableSet (A i)) :
    OddsDiverge l P R A ↔ Rejects l P R (fun i => (A i)ᶜ) := by
  constructor
  · intro h δ hd _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (1/δ) (ENNReal.div_lt_top ENNReal.one_ne_top hd.ne')) (fun _ => bot_le) ?_
    exact fun i => measure_mono fun x hx =>
      (ENNReal.div_le_div_right prob_le_one _).trans (ENNReal.div_le_div_left hx _)
  intro h C ht
  have hu : 1/(1+C) ∈ Ioo (0:ℝ≥0∞) ∞ :=
    ⟨ENNReal.div_pos one_ne_zero (by finiteness),ENNReal.div_lt_top ENNReal.one_ne_top (by simp)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h _ hu.1 hu.2) (fun _ => bot_le) ?_
  exact fun i => measure_mono fun x hx =>
    odds_upper_compl ((measure_add_measure_compl (hm i)).trans measure_univ) ht hx

end NonparametricBayes
