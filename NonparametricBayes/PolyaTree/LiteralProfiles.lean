/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.PublishedProfiles

/-! # Prior schedules without the lower truncation at eight
Castillo (2017), (9), p. 2079 and Theorems 2–3, pp. 2079–2081.
The definitions preceding (9) impose a floor, while the theorem
statements use the symbols for the sequences themselves. Both
readings admit the same profile bounds for positive child depths.
-/
@[expose] public section
noncomputable section
open Real Filter Set
open scoped NNReal
namespace NonparametricBayes

def rawPowerShape (δ : ℝ) (j : ℕ) :=
  ((2:ℝ)^(2*δ*(j+1:ℝ))).toNNReal

def rawLogShape (δ : ℝ) (j : ℕ) :=
  ((j+1:ℝ)*(2:ℝ)^(2*δ*(j+1:ℝ))).toNNReal

/-- The prior shapes and the projection depths form one of the schedules in the source paper, with
or without the lower truncation of the shapes. -/
def PublishedSchedule (δ : ℝ) (a : ℕ → ℝ≥0) (L : ℕ → ℕ) :=
  MatchedSchedule δ a L ∨ (a = rawPowerShape δ ∧ L = pureDepth δ) ∨
    (a = rawLogShape δ ∧ L = logDepth δ)

theorem rawPowerShape_profile {δ : ℝ} (hδ : 0 < δ) :
    ShapeProfile (rawPowerShape δ) ((2:ℝ)^(-δ)) (√(8+(2:ℝ)^(2*δ))) (fun _ => 1) := by
  refine shapeProfile_sqrt (by positivity) (by positivity) monotone_const
    (fun j => ⟨le_rfl,one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩) ?_
  intro j
  rw [rawPowerShape,Real.coe_toNNReal _ (by positivity),depth_power_eq,one_pow,mul_one]
  exact ⟨one_le_rpow one_le_two (by positivity),le_add_of_nonneg_left (by norm_num)⟩

theorem rawLogShape_profile {δ : ℝ} (hδ : 0 < δ) :
    ShapeProfile (rawLogShape δ) ((2:ℝ)^(-δ)) (√(8+(2:ℝ)^(2*δ)))
      (fun j => √(j+1:ℝ)) := by
  refine shapeProfile_sqrt (by positivity) (by positivity) ?_
    (fun j => ⟨one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]),le_rfl⟩) ?_
  · intro i j hij
    exact sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1)
  intro j
  rw [rawLogShape,Real.coe_toNNReal _ (by positivity),mul_assoc (j+1:ℝ),
    depth_power_eq,sq_sqrt (by positivity),mul_comm (j+1:ℝ)]
  exact ⟨le_mul_of_one_le_left (by positivity) (one_le_rpow one_le_two (by positivity)),
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)⟩

theorem PublishedSchedule.exists_spec {δ : ℝ} {a : ℕ → ℝ≥0} {L : ℕ → ℕ}
    (h : PublishedSchedule δ a L) (hδ : 0 < δ) :
    ∃ s B, ShapeProfile a ((2:ℝ)^(-δ)) (√(8+(2:ℝ)^(2*δ))) s ∧
      0 < B ∧ Tendsto L atTop atTop ∧
      ∀ᶠ n in atTop, ProfileCut ((2:ℝ)^(-δ)) s B n (L n) := by
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.exists_spec hδ
  · exact ⟨_,_,rawPowerShape_profile hδ,zero_lt_one,tendsto_pureDepth hδ,
      eventually_profileCut_pureDepth hδ⟩
  exact ⟨_,_,rawLogShape_profile hδ,sqrt_pos.mpr (depthCost_pos (depthBase_gt hδ)),
    tendsto_logDepth hδ,eventually_profileCut_logDepth hδ⟩

end NonparametricBayes
