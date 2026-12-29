/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.CdfGenerator

/-! # A single exceptional set for all data of a fixed length
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. Only ranks and the beta perturbation enter the exceptional event.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

open scoped unitInterval

def price (a : ℝ) (n : ℕ) (y : ℝ) := 2*(a*log 2+y) + rankPrice n y

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : Measure ℝ} [IsFiniteMeasure α] {D : Measure Draw} [IsProbabilityMeasure D]
    {V : ℕ → I → ℝ} {n : ℕ} {p : Ω → Fin n → ℝ} {g : Ω → Rank n → ℝ}

theorem measure_simulation_le (h : Mixes α D V) (i : Fin n)
    (hp : MeasurePreserving p P (uniformLaw n)) (hg : Measurable g) (ht : tracks P g p)
    {y : ℝ} (hy : 0 < y) :
    simulation D P {z | ∃ (x : Fin n → ℝ) (t : ℝ),
      price (α.real univ) n y ≤ gap x (post i (V n) p x z) (g z.1.2) t} ≤
        ENNReal.ofReal (2*exp (-y)) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  obtain ⟨hm,hv,hb,_⟩ := h n hn
  let A := {u | 2*(α.real univ*log 2+y) ≤ (n:ℝ)*V n u}
  let B := (fun ω => (g ω,p ω)) ⁻¹' crossing n (rankPrice n y)
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_const.mul hm)
  have hB : MeasurableSet B :=
    (measurableSet_crossing _ _).preimage (hg.prodMk hp.measurable)
  have hl := measurePreserving_last_proj (D := D) (P := P)
  have hr := measurePreserving_fst_snd (D := D) (P := P)
  have h₁ := hl.quasiMeasurePreserving.ae hv
  have h₂ := hr.quasiMeasurePreserving.ae (hp.quasiMeasurePreserving.ae (uniform_support hn))
  have ha : simulation D P (Prod.snd ⁻¹' A) ≤ ENNReal.ofReal (exp (-y)) :=
    (hl.measure_preimage hA.nullMeasurableSet).trans_le (hb y hy)
  have hc : simulation D P ((fun z : Augmented Ω => z.1.2) ⁻¹' B) ≤ ENNReal.ofReal (exp (-y)) :=
    (hr.measure_preimage hB.nullMeasurableSet).trans_le (ht y)
  rw [two_mul,ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add ha hc))
  filter_upwards [h₁,h₂] with z hv' hp'
  rintro ⟨x,t,hx⟩
  apply or_iff_not_imp_left.mpr
  intro hn'
  have hd : (n:ℝ)*V n z.2 < 2*(α.real univ*log 2+y) := lt_of_not_ge hn'
  refine ⟨rankAt x t,?_⟩
  change rankPrice n y ≤ discrepancy (g z.1.2) (p z.1.2) (rankAt x t)
  unfold price at hx
  linarith [gap_le_add_discrepancy (p := p) i (V n) x z hp' hv' (g z.1.2) t]

end NonparametricBayes.KieferCoupling
