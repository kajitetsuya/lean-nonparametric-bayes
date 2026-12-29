/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterVariance
import EmpiricalProcess.Bootstrap.InProbability
import EmpiricalProcess.Donsker.Characterization

/-! # Small outer mean oscillation for Donsker classes
GV (2017), Theorem 12.2, pp. 364–365. The supremum in the
equicontinuity assumption is not assumed measurable.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Real Set Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
namespace NonparametricBayes.OuterTest

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {F : Set (X → ℝ)} {G : X → ℝ} {δ : ℝ}

def centeredPairs (P : Measure X) (F : Set (X → ℝ)) (δ : ℝ) :=
  (fun h z => h z - ∫ y, h y ∂P) '' pairDiff F P δ

def budget (P : Measure X) (G : X → ℝ) (z : X) :=
  2*|G z| + ∫ y, 2*|G y| ∂P

theorem budget_nonneg (P : Measure X) (G : X → ℝ) (z : X) : 0 ≤ budget P G z :=
  add_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

theorem memLp_budget (hG : MemLp G 2 P) : MemLp (budget P G) 2 P :=
  (hG.abs.const_mul 2).add (memLp_const _)

omit [IsProbabilityMeasure P] in
theorem aemeasurable_budget (P : Measure X) (hm : AEMeasurable G P) :
    AEMeasurable (budget P G) P := by
  unfold budget
  fun_prop

theorem centeredPairs_le (hG : MemLp G 2 P) (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z) :
    ∀ h ∈ centeredPairs P F δ, ∀ z, |h z| ≤ budget P G z := by
  have hi : Integrable (fun y => 2*|G y|) P := ((hG.integrable one_le_two).abs.const_mul _)
  have hb : ∀ h ∈ pairDiff F P δ, ∀ z, |h z| ≤ 2*|G z| := by
    rintro _ ⟨f,hf,g,hg',_,rfl⟩ z
    refine (abs_sub (f z) (g z)).trans ?_
    linarith [hg f hf z,hg g hg' z,le_abs_self (G z)]
  rintro _ ⟨h,hh,rfl⟩ z
  exact (abs_sub _ _).trans (add_le_add (hb h hh z)
    (abs_integral_le_integral_of_envelope hi hb hh))

def evals (H : Set (X → ℝ)) (h : H) := (h : X → ℝ)

theorem exists_eventually_outerLIntegral_pi_le (hd : IsDonskerL2 P F) (hm : AEMeasurable G P)
    (hG : MemLp G 2 P)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z) {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      outerLIntegral (Measure.pi fun _ : Fin n => P)
        (rowNorm (evals (centeredPairs P F δ)) n) ≤ ENNReal.ofReal ε := by
  let v := ∫ z, budget P G z^2 ∂P
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨d,hd₀,hd'⟩ := hd.2.2 (ε/8) (by positivity) (smallChance v ε)
    (smallChance_pos hv he)
  refine ⟨d,hd₀,?_⟩
  filter_upwards [hd',eventually_gt_atTop 0] with n hn hn'
  refine outerLIntegral_pi_le P _ (aemeasurable_budget P hm) (budget_nonneg P G)
    (memLp_budget hG).integrable_sq (fun h => centeredPairs_le hG hg _ h.2) hn' he ?_
  refine (measure_mono ?_).trans hn
  intro ω hw
  change ENNReal.ofReal (ε/8) < rowNorm (evals (centeredPairs P F d)) n (fun i => ω i) at hw
  unfold rowNorm at hw
  obtain ⟨h,hh⟩ := lt_iSup_iff.mp hw
  rcases h with ⟨_,u,⟨f,hf,g,hg',hu,rfl⟩,rfl⟩
  rw [Real.eNorm_eq_ofReal_abs] at hh
  exact ⟨f,hf,g,hg',hu,lt_of_not_ge fun hle => hh.not_ge (ENNReal.ofReal_le_ofReal hle)⟩

end NonparametricBayes.OuterTest
end
