/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.TruncatedChord

/-! # A Dirichlet vector coupled to the full bridge grid
Ray and van der Vaart, EJS 15 (2021), Theorem 2, p. 2228. No dyadic restriction and no auxiliary threshold in the construction of the joint law.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n N : ℕ}

def rankPrice (n : ℕ) (x : ℝ) := 3088 * (4*(5*((2/log 2)*log n)+x))

def tracks (P : Measure Ω) (g : Ω → Rank n → ℝ) (p : Ω → Fin n → ℝ) :=
  ∀ x : ℝ, P {ω | ∃ k, rankPrice n x ≤ discrepancy (g ω) (p ω) k} ≤
    ENNReal.ofReal (exp (-x))

theorem projected_tracks {E : Ω → ℝ} {p : Ω → Fin N → ℝ} {g : Ω → Rank N → ℝ}
    {b : ℝ} (hc : Coupled P p g E b) (hn : 0 < n) (h : n ≤ N) (hN : N ≤ n+n)
    (hb : b ≤ 5*((2/log 2)*log n)) :
    tracks P (fun ω => project h (g ω)) (fun ω => restrictWeights h (p ω)) := by
  intro x
  have hp := hc.1.quasiMeasurePreserving.ae (uniform_support (hn.trans_le h))
  obtain ⟨_,_,_,hm,ht,he⟩ := hc
  refine (measure_mono_ae ?_).trans (path_tail_le hm he x)
  filter_upwards [hp,ht] with ω hw hω
  rintro ⟨k,hk⟩
  have he' := discrepancy_le hn h hN hw hω k
  change 4*(b+x) ≤ E ω
  unfold rankPrice at hk
  linarith

theorem project_measurable (h : n ≤ N) : Measurable (project h) := by
  unfold project
  fun_prop

theorem exists_arbitrary_grid (hn : 0 < n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (p : Ω → Fin n → ℝ) (g : Ω → Rank n → ℝ),
    IsProbabilityMeasure P ∧ MeasurePreserving p P (uniformLaw n) ∧
      Measurable g ∧ Centered P g (grid n) ∧ tracks P g p := by
  have hd : ∃ d : ℕ, n ≤ 2^d ∧ 2^d ≤ n+n ∧ (d:ℝ) ≤ (2/log 2)*log n := by
    by_cases h : n = 1
    · subst n
      exact ⟨0,by norm_num⟩
    refine ⟨Nat.log 2 n+1,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le,?_,
      depth_bound_le n (by omega)⟩
    rw [pow_succ,mul_two]
    exact Nat.add_le_add (Nat.pow_log_le_self 2 hn.ne') (Nat.pow_log_le_self 2 hn.ne')
  obtain ⟨d,h,hN,hb⟩ := hd
  obtain ⟨Ω,m,P,p,g,E,hP,hc⟩ := hasCoupling_two_pow d
  have hp : MeasurePreserving (restrictWeights h) (uniformLaw (2^d)) (uniformLaw n) :=
    ⟨measurable_restrictWeights h,map_restrictWeights_eq_uniformLaw hn h⟩
  exact ⟨Ω,m,P,_,_,hP,hp.comp hc.1,(project_measurable h).comp hc.2.1,
    centered_project hc.2.2.1 hn h,projected_tracks hc hn h hN
      (mul_le_mul_of_nonneg_left hb (by norm_num))⟩

end NonparametricBayes.KieferCoupling
