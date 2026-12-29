/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CodedProjection
public import NonparametricBayes.PolyaTree.MatchedCut

/-! # The two published shape and projection schedules
Castillo (2017), (9), p. 2079 and (11)–(13), p. 2080,
with the respective pairings in the proof on pp. 2091–2092.
The common profile bound applies also without a floor at eight.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology
namespace NonparametricBayes

def MatchedSchedule (δ : ℝ) (a : ℕ → ℝ≥0) (L : ℕ → ℕ) : Prop :=
  (a = geometricShape δ ∧ L = pureDepth δ) ∨
  (a = castilloShape δ ∧ L = logDepth δ)

theorem depth_power_eq (δ : ℝ) (j : ℕ) :
    (2:ℝ)^(2*δ*(j+1:ℝ))*(((2:ℝ)^(-δ))^j)^2 = (2:ℝ)^(2*δ) := by
  rw [← rpow_mul_natCast zero_le_two,← rpow_mul_natCast zero_le_two,← rpow_add zero_lt_two]
  congr 1
  push_cast
  ring

theorem geometricShape_le {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    (geometricShape δ j:ℝ)*(((2:ℝ)^(-δ))^j)^2 ≤ 8+(2:ℝ)^(2*δ) := by
  have hd := dyadic_decay_mem_Ioo hδ
  have hs : (((2:ℝ)^(-δ))^j)^2 ≤ 1 :=
    pow_le_one₀ (by positivity) (pow_le_one₀ hd.1.le hd.2.le)
  rw [geometricShape,Real.coe_toNNReal _ (by positivity),max_mul_of_nonneg _ _
    (sq_nonneg _),depth_power_eq]
  exact max_le (by linarith [rpow_pos_of_pos zero_lt_two (2*δ)]) (by linarith)

theorem shapeProfile_sqrt {d K : ℝ} (hd : 0 < d) (hK : 0 < K) {a : ℕ → ℝ≥0} {s : ℕ → ℝ}
    (hm : Monotone s) (hs : ∀ j : ℕ, s j ∈ Icc (1:ℝ) (√(j+1:ℝ)))
    (ha : ∀ j, (a j:ℝ)*(d^j)^2 ∈ Icc ((s j)^2) (K*(s j)^2)) :
    ShapeProfile a d (√K) s := by
  refine ⟨hm,sqrt_pos.mpr hK,fun j => ⟨(hs j).1,(hs j).2,?_,?_⟩⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (NNReal.coe_nonneg _)]
    exact (ha j).1
  have hp := zero_lt_one.trans_le (hs j).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hK.le,sq_sqrt (NNReal.coe_nonneg _)]
  exact (ha j).2

theorem geometricShape_profile {δ : ℝ} (hδ : 0 < δ) :
    ShapeProfile (geometricShape δ) ((2:ℝ)^(-δ)) (√(8+(2:ℝ)^(2*δ))) (fun _ => 1) := by
  refine shapeProfile_sqrt (by positivity) (by positivity) monotone_const
    (fun j => ⟨le_rfl,one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩) ?_
  intro j
  simp only [one_pow,mul_one]
  exact ⟨shapeFloor_geometricShape hδ j,geometricShape_le hδ j⟩

theorem castilloShape_profile {δ : ℝ} (hδ : 0 < δ) :
    ShapeProfile (castilloShape δ) ((2:ℝ)^(-δ)) (√(8+(2:ℝ)^(2*δ)))
      (fun j => √(j+1:ℝ)) := by
  refine shapeProfile_sqrt (by positivity) (by positivity) ?_
    (fun j => ⟨one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]),le_rfl⟩) ?_
  · intro i j hij
    exact sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1)
  intro j
  rw [sq_sqrt (by positivity)]
  exact castilloShape_mem_Icc_add_one hδ j

theorem MatchedSchedule.exists_spec {δ : ℝ} {a : ℕ → ℝ≥0} {L : ℕ → ℕ}
    (h : MatchedSchedule δ a L) (hδ : 0 < δ) :
    ∃ s B, ShapeProfile a ((2:ℝ)^(-δ)) (√(8+(2:ℝ)^(2*δ))) s ∧
      0 < B ∧ Tendsto L atTop atTop ∧
      ∀ᶠ n in atTop, ProfileCut ((2:ℝ)^(-δ)) s B n (L n) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,geometricShape_profile hδ,zero_lt_one,tendsto_pureDepth hδ,
      eventually_profileCut_pureDepth hδ⟩
  exact ⟨_,_,castilloShape_profile hδ,sqrt_pos.mpr (depthCost_pos (depthBase_gt hδ)),
    tendsto_logDepth hδ,eventually_profileCut_logDepth hδ⟩

end NonparametricBayes
