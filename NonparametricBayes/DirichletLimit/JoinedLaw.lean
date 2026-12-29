/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.DirichletLimit.JoinedMass

/-! # Pasting independent unit Dirichlet blocks
Ray and van der Vaart, EJS 15 (2021), Theorems 2–3, pp. 2228–2229. The total in either block supplies the beta shape.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.KieferCoupling

variable {n m : ℕ}

def uniformLaw (n : ℕ) := dirichletLaw (fun _ : Fin n => 1)
theorem isProbabilityMeasure_uniformLaw (n : ℕ) : IsProbabilityMeasure (uniformLaw n) := by
  unfold uniformLaw;infer_instance

attribute [instance] isProbabilityMeasure_uniformLaw

theorem uniform_support (hn : 0 < n) :
    ∀ᵐ x ∂uniformLaw n, OnFace (fun _ => 1) x :=
  dirichletLaw_onFace ⟨⟨0,hn⟩,zero_lt_one⟩

theorem map_joinMass_eq_uniformLaw (hn : 0 < n) (hm : 0 < m) :
    (((uniformLaw n).prod (uniformLaw m)).prod (betaMeasure n m)).map joinMass =
      uniformLaw (n+m) := by
  let a := leftPad m (fun _ : Fin n => (1:ℝ≥0))
  let b := rightPad n (fun _ : Fin m => (1:ℝ≥0))
  have ha : ∑ i, a i = n := by simp [a,leftPad,sum_groupMass]
  have hb : ∑ i, b i = m := by simp [b,rightPad,sum_groupMass]
  have he : a+b = fun _ => 1 := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [a,b,leftPad_eq,rightPad_eq_zero]
    intro j
    simp [a,b,leftPad_eq_zero,rightPad_eq]
  have h := map_convexVector_eq_dirichletLaw a b (by rw [ha];positivity) (by rw [hb];positivity)
  rw [ha,hb,he,NNReal.coe_natCast,NNReal.coe_natCast] at h
  have hf : Measurable (leftPad m (A := ℝ) (n := n)) := measurable_groupMass _
  have hg : Measurable (rightPad n (A := ℝ) (m := m)) := measurable_groupMass _
  have h₁ : (uniformLaw n).map (leftPad m) = dirichletLaw a := dirichletLaw_groupMass _ _
  have h₂ : (uniformLaw m).map (rightPad n) = dirichletLaw b := dirichletLaw_groupMass _ _
  rw [← h₁,← h₂,Measure.map_prod_map _ _ hf hg] at h
  have := isProbabilityMeasureBeta (by positivity : 0 < (n:ℝ)) (by positivity : 0 < (m:ℝ))
  have hp := Measure.map_prod_map ((uniformLaw n).prod (uniformLaw m))
    (betaMeasure n m) (hf.prodMap hg) measurable_id
  rw [Measure.map_id] at hp
  rw [hp,Measure.map_map measurable_convexVector ((hf.prodMap hg).prodMap measurable_id)] at h
  exact h

end NonparametricBayes.KieferCoupling
