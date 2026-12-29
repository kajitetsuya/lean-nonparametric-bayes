/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.RegressionTree.BoxLeakage

/-! # Leakage of a matched box partition
Jeong and Ročková, arXiv:2008.06620v5, Theorem 1(i)–(ii), PDF p. 21. The comparison law may be
any probability dominated by coordinate volume. Normalized
unit-cube volume is one example. Endpoint conventions do not enter
the geometric calculation.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.RegressionTree

variable {R I : Type*} [Fintype R] [Fintype I]

def cuboid (A : I → Set ℝ) := univ.pi A

theorem interior_match_le {a b u v c : ℝ} {B : Set ℝ}
    (hl : |a-u| ≤ c) (hu : |b-v| ≤ c) (hb : Ioo u v ⊆ B) :
    Ioo (a+c) (b-c) ⊆ B := by
  intro x hx
  apply hb
  constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hu).2,hx.1,hx.2]

theorem matched_leakage_le (A B : R → I → Set ℝ) (S : Finset I) {c w : ℝ}
    (hc : 0 ≤ c) (hw : 0 < w)
    (ho : ∀ r i, i ∉ S → A r i ⊆ B r i)
    (ha : ∀ r i, i ∈ S → ∃ a b u v : ℝ, w ≤ b-a ∧
      Ioo a b ⊆ A r i ∧ A r i ⊆ Icc a b ∧ Ioo u v ⊆ B r i ∧ |a-u| ≤ c ∧ |b-v| ≤ c)
    (ht : (∑ r, Measure.pi (fun _ : I => volume) (cuboid (A r))) ≤ 1)
    {μ : Measure (I → ℝ)} (hμ : μ ≤ Measure.pi fun _ => volume) {G : Set (I → ℝ)}
    (hg : ∀ᵐ x ∂μ, x ∉ G → ∃ r, x ∈ cuboid (A r) ∧ x ∉ cuboid (B r)) :
    μ Gᶜ ≤ S.card * ENNReal.ofReal (2*c/w) := by
  have hh (r : R) : Measure.pi (fun _ : I => volume) (cuboid (A r) \ cuboid (B r)) ≤
      S.card * ENNReal.ofReal (2*c/w) * Measure.pi (fun _ : I => volume) (cuboid (A r)) := by
    refine box_miss_le _ _ _ S (ho r) ?_
    intro i hi
    obtain ⟨a,b,u,v,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha r i hi
    exact side_miss_le hc hw h₁ h₂ h₃ (interior_match_le h₅ h₆ h₄)
  let T := ⋃ r, cuboid (A r) \ cuboid (B r)
  have he : μ Gᶜ ≤ μ T := by
    refine measure_mono_ae ?_
    filter_upwards [hg] with x hx
    exact fun h => mem_iUnion.mpr (hx h)
  exact he.trans ((hμ T).trans (total_miss_le hh ht (Subset.rfl)))

theorem cube_volume_eq_one (I : Type*) [Fintype I] :
    Measure.pi (fun _ : I => volume) (cuboid (fun _ => Icc (0:ℝ) 1)) = 1 := by
  rw [cuboid,Measure.pi_pi]
  simp [Real.volume_Icc]

theorem ae_zero_error_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {G : Set X} (hg : μ Gᶜ = 0) {D : ℝ}
    (h : ∀ x ∈ G, |f x-g x| ≤ D) : ∀ᵐ x ∂μ, |f x-g x| ≤ D :=
  (ae_iff.mpr (show μ {x | x ∉ G} = 0 from hg)).mono h

end NonparametricBayes.RegressionTree
