/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.GammaMoments
public import NonparametricBayes.Dirichlet.GammaSum

/-! # Domination of centered gamma weights
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Lemmas 10 and 11. A centered gamma variable is the conditional mean of a centered gamma variable with a larger shape. By Jensen's inequality the mean of a supremum of weighted sums increases with the shapes. The supremum is over an arbitrary set, and it is measurable because the weights are finitely many.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.GammaDomination
open GammaMoments

/-- The sum of two independent gamma variables with the same scale. -/
theorem map_fst_eq_gammaCell (a b : ℝ≥0) :
    ((gammaCell a).prod (gammaCell b)).map (fun x => x.1+x.2) = gammaCell (a+b) := by
  have h := map_sum_eq_gammaCell (fun i : Fin 2 => if i = 0 then a else b)
  have h₁ := (measurePreserving_finTwoArrow_vec (gammaCell a) (gammaCell b)).map_eq
  have h₂ : (Measure.pi fun i : Fin 2 => gammaCell (if i = 0 then a else b)) = Measure.pi ![gammaCell a,gammaCell b] := by
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [h₂] at h
  rw [← h₁,Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  simpa [Fin.sum_univ_two,Function.comp_def] using h

variable {n : ℕ} {ι : Sort*}

/-- The supremum of the weighted sums. -/
def supSum (v : ι → Fin n → ℝ) (w : Fin n → ℝ) : ℝ≥0∞ := ⨆ t, ‖∑ i, w i*v t i‖ₑ

theorem measurable_supSum (v : ι → Fin n → ℝ) : Measurable (supSum v) := by
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_iSup fun t => Continuous.lowerSemicontinuous ?_)
  fun_prop

/-- The mean of the supremum increases with the shapes. -/
theorem supSum_mono (v : ι → Fin n → ℝ) {a b : Fin n → ℝ≥0} (h : ∀ i, a i ≤ b i) :
    ∫⁻ x, supSum v (fun i => x i-a i) ∂(Measure.pi fun i => gammaCell (a i)) ≤ ∫⁻ x, supSum v (fun i => x i-b i) ∂(Measure.pi fun i => gammaCell (b i)) := by
  let μ := Measure.pi fun i => gammaCell (a i)
  let ν := Measure.pi fun i => gammaCell (b i-a i)
  have h₁ : MeasurePreserving (fun z : Fin n → ℝ × ℝ => fun i => (z i).1+(z i).2) (Measure.pi fun i => (gammaCell (a i)).prod (gammaCell (b i-a i))) (Measure.pi fun i => gammaCell (b i)) :=
    measurePreserving_pi _ _ fun i =>
      ⟨measurable_fst.add measurable_snd,
        (map_fst_eq_gammaCell _ _).trans (by rw [add_tsub_cancel_of_le (h i)])⟩
  have h₂ := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun i => gammaCell (a i)) (fun i => gammaCell (b i-a i))).symm
  have h₃ : MeasurePreserving (fun z : (Fin n → ℝ) × (Fin n → ℝ) => fun i => z.1 i+z.2 i) (μ.prod ν) (Measure.pi fun i => gammaCell (b i)) := h₁.comp h₂
  have hm : Measurable fun x : Fin n → ℝ => supSum v (fun i => x i-b i) := (measurable_supSum v).comp (by fun_prop)
  have hm₁ : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => supSum v fun i => z.1 i+z.2 i-b i := hm.comp h₃.measurable
  rw [← h₃.lintegral_comp hm,lintegral_prod (fun z : (Fin n → ℝ) × (Fin n → ℝ) => supSum v fun i => z.1 i+z.2 i-b i) hm₁.aemeasurable]
  refine lintegral_mono fun x => iSup_le fun t => ?_
  have hi (i : Fin n) : Integrable (fun y : Fin n → ℝ => y i) ν :=
    ((measurePreserving_eval (fun i => gammaCell (b i-a i)) i).integrable_comp aestronglyMeasurable_id).mpr ((gamma_memLp _).integrable one_le_two)
  have he (i : Fin n) : ∫ y, y i ∂ν = b i-a i := by
    have h₄ := (measurePreserving_eval (fun i => gammaCell (b i-a i)) i)
    have h₅ := integral_map (μ := ν) (φ := fun y : Fin n → ℝ => y i) h₄.measurable.aemeasurable (f := fun y : ℝ => y) aestronglyMeasurable_id
    rw [← h₅]
    refine (congrArg (fun ρ : Measure ℝ => ∫ y, y ∂ρ) h₄.map_eq).trans ?_
    rw [integral_gammaCell_eq,NNReal.coe_sub (h i)]
  have h₅ : ∑ i, (x i-a i)*v t i = ∫ y, ∑ i, (x i+y i-b i)*v t i ∂ν := by
    have h₆ (i : Fin n) : Integrable (fun y : Fin n → ℝ => (x i+y i-b i)*v t i) ν := (((integrable_const _).add (hi i)).sub (integrable_const _)).mul_const _
    rw [integral_finsetSum _ fun i _ => h₆ i]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₇ : ∫ y, (x i+y i-b i) ∂ν = x i-a i := by
      have h₈ : Integrable (fun y : Fin n → ℝ => x i+y i) ν := (integrable_const _).add (hi i)
      rw [integral_sub h₈ (integrable_const _),integral_add (integrable_const _) (hi i),he i]
      simp
      ring
    rw [integral_mul_const,h₇]
  rw [h₅]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  exact le_iSup (fun t => ‖∑ i, (x i+y i-b i)*v t i‖ₑ) t

end NonparametricBayes.GammaDomination
