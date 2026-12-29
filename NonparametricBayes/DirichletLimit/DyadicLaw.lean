/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.TreeRow

/-! # Dyadic coupling with explicit failure probability
Ray and van der Vaart, EJS 15 (2021), Theorem 2, p. 2228. No restrictions on the depth of the tree.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

theorem singleton_coupled :
    Coupled (uniformLaw 1) id (fun _ _ => 0) (fun _ => 0) 0 := by
  refine ⟨MeasurePreserving.id _,measurable_const,?_,measurable_const,?_,?_⟩
  · intro J hJ x w
    have hz (i j : Rank 1) : grid 1 i j = 0 := by
      fin_cases i <;> fin_cases j <;> norm_num [grid]
    simp [hz,wave,spectrum]
  · filter_upwards [uniform_support one_pos] with p hp
    refine ⟨fun _ _ => rfl,fun k => ?_⟩
    have hk : k.val = 0 ∨ k.val = 1 := by omega
    have he : massTo p k.val = fraction k := by
      rcases hk with h|h
      · rw [fraction,h,massTo_zero];simp
      rw [fraction,h,massTo_eq_sum,hp.1];simp
    have ht : fraction k ∈ Icc (0:ℝ) 1 := (atRank 1 k).property
    change Chord _ _ (massTo p k.val) _ _
    rw [he]
    refine ⟨ht,ht,fun A _ => ?_⟩
    simp [potential,sq_nonneg]
  simp [mg]

def HasCoupling (n : ℕ) (b : ℝ) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (p : Ω → Fin n → ℝ) (g : Ω → Rank n → ℝ) (E : Ω → ℝ),
    IsProbabilityMeasure P ∧ Coupled P p g E b

theorem hasCoupling_two_pow (d : ℕ) : HasCoupling (2^d) (5*d) := by
  induction d with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,mul_zero]
    exact ⟨Fin 1 → ℝ,inferInstance,uniformLaw 1,id,_,_,inferInstance,singleton_coupled⟩
  | succ d ih =>
    obtain ⟨Ω,m,P,p,g,E,hP,h⟩ := ih
    have hn : 0 < 2^d := by positivity
    have := isProbabilityMeasure_splitLaw hn
    rw [pow_succ,mul_two,Nat.cast_succ,show 5*((d:ℝ)+1) = 5*d+5 by ring]
    exact ⟨(Ω × Ω) × ℝ × ℝ,inferInstance,(P.prod P).prod (splitLaw ↑(2^d:ℕ)),_,_,_,
      inferInstance,h.double hn⟩

theorem path_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → ℝ} {b : ℝ} (hm : Measurable E)
    (he : (∫⁻ ω, mg (E ω) ∂P) ≤ ENNReal.ofReal (exp b)) (x : ℝ) :
    P {ω | 4*(b+x) ≤ E ω} ≤ ENNReal.ofReal (exp (-x)) := by
  have ht := meas_ge_le_lintegral_div (μ := P) (measurable_mg.comp hm).aemeasurable
    (ENNReal.ofReal_pos.mpr (exp_pos (b+x))).ne' ENNReal.ofReal_ne_top
  refine (measure_mono ?_).trans (ht.trans ?_)
  · intro ω hω
    change 4*(b+x) ≤ E ω at hω
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith : b+x ≤ E ω/4))
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    ENNReal.ofReal_ne_top,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    show -x+(b+x) = b by ring]
  exact he

end NonparametricBayes.KieferCoupling
