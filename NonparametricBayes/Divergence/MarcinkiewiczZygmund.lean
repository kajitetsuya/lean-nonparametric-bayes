/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Divergence.SignedGhost
public import NonparametricBayes.Divergence.SquareEnergy

/-! # Marcinkiewicz–Zygmund inequality
GV (2017), Lemma K.4, p. 610. A concrete nonoptimal constant works
for all finite index types, arbitrarily distributed independent centered
integrable variables, and all real orders at least two.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℝ}

def momentConstant (p : ℝ) := 2 * Real.exp (p^2/2) * (2:ℝ)^p

theorem momentConstant_pos (p : ℝ) : 0 < momentConstant p := by
  unfold momentConstant
  positivity

theorem ghost_energy_compare_le {p : ℝ} (hp : 2 ≤ p) (hm : ∀ i, Measurable (X i)) :
    (∫⁻ z, ENNReal.ofReal ((∑ i, (X i z.1 - X i z.2)^2) ^ (p/2)) ∂P.prod P) ≤
      ENNReal.ofReal ((2:ℝ)^p) *
        ∫⁻ ω, ENNReal.ofReal ((∑ i, X i ω ^ 2) ^ (p/2)) ∂P := by
  let g := fun ω => ENNReal.ofReal ((∑ i, X i ω ^ 2) ^ (p/2))
  have hg : Measurable g := by unfold g; fun_prop
  let c := ENNReal.ofReal ((2:ℝ)^p/2)
  calc
    _ ≤ ∫⁻ z, c * (g z.1 + g z.2) ∂P.prod P := by
      apply lintegral_mono
      intro z
      have hh := ENNReal.ofReal_le_ofReal (energy_sub_rpow_le hp
        (fun i => X i z.1) (fun i => X i z.2))
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)] at hh
      exact hh
    _ = _ := by
      have h₁ : (∫⁻ z, g z.1 ∂P.prod P) = ∫⁻ ω, g ω ∂P := by
        rw [← lintegral_map hg measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      have h₂ : (∫⁻ z, g z.2 ∂P.prod P) = ∫⁻ ω, g ω ∂P := by
        rw [← lintegral_map hg measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
      have he : c+c = ENNReal.ofReal ((2:ℝ)^p) := by
        unfold c
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left (show Measurable (fun z : Ω × Ω => g z.1) from hg.comp measurable_fst),
        h₁,h₂,mul_add,← add_mul,he]

/-- First inequality in K.4. No finite p-moment premise. -/
theorem marcinkiewicz_zygmund {p : ℝ} (hp : 2 ≤ p)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hint : ∀ i, Integrable (X i) P) (hz : ∀ i, (∫ ω, X i ω ∂P) = 0) :
    (∫⁻ ω, ENNReal.ofReal (|∑ i, X i ω|^p) ∂P) ≤
      ENNReal.ofReal (momentConstant p) *
        ∫⁻ ω, ENNReal.ofReal ((∑ i, X i ω ^ 2) ^ (p/2)) ∂P := by
  let f := fun ω => ∑ i, X i ω
  have hf : Measurable f := Finset.measurable_sum _ fun i _ => hm i
  have h₁ : Integrable f P := integrable_finsetSum _ fun i _ => hint i
  have h₂ : (∫ ω, f ω ∂P) = 0 := by
    unfold f
    rw [integral_finsetSum _ (fun i _ => hint i)]
    simp [hz]
  apply (ghost_moment_le hf h₁ h₂ (by linarith : 1 ≤ p)).trans
  apply (ghost_energy_le (by linarith : 0 < p) hm hi).trans
  conv_rhs => rw [momentConstant, ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact mul_le_mul' le_rfl (ghost_energy_compare_le hp hm)

omit [IsProbabilityMeasure P] in
/-- Second inequality in K.4. This step requires no independence. -/
theorem moment_energy_le {p : ℝ} (hp : 2 ≤ p) (hm : ∀ i, Measurable (X i)) :
    (∫⁻ ω, ENNReal.ofReal ((∑ i, X i ω ^ 2) ^ (p/2)) ∂P) ≤
      ENNReal.ofReal ((Fintype.card I : ℝ)^(p/2-1)) *
        ∑ i, ∫⁻ ω, ENNReal.ofReal (|X i ω|^p) ∂P := by
  have hg (i) : Measurable (fun ω => ENNReal.ofReal (|X i ω|^p)) := by fun_prop
  rw [← lintegral_finsetSum _ (fun i _ => hg i),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  have h := ENNReal.ofReal_le_ofReal (energy_rpow_le hp (fun i => X i ω))
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at h
  exact h

end NonparametricBayes
