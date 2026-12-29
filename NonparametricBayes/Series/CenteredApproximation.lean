/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.StableSynthesis

/-! # Centering an approximating log series
GV (2017), Theorem 9.1 and Lemma 9.6, pp. 234–236.
The raw approximation need not satisfy a sum constraint.
We absorb its coefficient mean into a representative of the truth.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace NonparametricBayes
variable {I X : Type*} [Fintype I] [MeasurableSpace X] {μ P : Measure X}
    {B : I → X → ℝ} {M L ε : ℝ} {f : X → ℝ}

def coefficientMean (u : I → ℝ) : ℝ := (∑ i, u i)/Fintype.card I

theorem coefficientMean_abs_le [Nonempty I] {u : I → ℝ} (hu : ∀ i, |u i| ≤ M) :
    |coefficientMean u| ≤ M := by
  rw [coefficientMean,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _),
    div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)).trans_eq ?_
  simp [mul_comm]

def centerCoefficients [Nonempty I] (u : I → ℝ) : centeredSpace I :=
  ⟨WithLp.toLp 2 (fun i => u i-coefficientMean u),by
    change ∑ i, (u i-coefficientMean u) = 0
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      coefficientMean,mul_div_cancel₀ _ (by positivity),sub_self]⟩

theorem centerCoefficients_mem [Nonempty I] {u : I → ℝ} (hu : ∀ i, |u i| ≤ M/2) :
    centerCoefficients u ∈ seriesBox I M := by
  intro i
  change |u i-coefficientMean u| ≤ M
  exact (abs_sub _ _).trans ((add_le_add (hu i) (coefficientMean_abs_le hu)).trans_eq (by ring))

theorem BoundedTilt.shift (h : BoundedTilt μ P f L) {c : ℝ} (hc : |c| ≤ M) :
    BoundedTilt μ P (fun x => f x-c) (L+M) := by
  obtain ⟨hf,hf',a,ha,hp⟩ := h
  refine ⟨hf.sub measurable_const,hf'.mono fun x hx => (abs_sub _ _).trans (add_le_add hx hc),
    a-c,(abs_sub _ _).trans (add_le_add ha hc),?_⟩
  simpa only [sub_sub_sub_cancel_right] using hp

theorem squareEnergy_le_ofReal_sq_of_uniform [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, |f x| ≤ ε) :
    squareEnergy μ f ≤ ENNReal.ofReal (ε^2) := by
  have he : (fun x => ENNReal.ofReal (f x ^ 2)) ≤ᵐ[μ] fun _ => ENNReal.ofReal (ε^2) :=
    h.mono fun x hx => ENNReal.ofReal_le_ofReal (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  exact (lintegral_mono_ae he).trans_eq (by simp)

theorem UnityBasis.exists_mem_seriesBox [Nonempty I] [IsProbabilityMeasure μ]
    (h : UnityBasis μ B) (hp : BoundedTilt μ P f L)
    {u : I → ℝ} (hu : ∀ i, |u i| ≤ M/2)
    (ha : ∀ᵐ x ∂μ, |f x-basisSeries B u x| ≤ ε) :
    ∃ (z : centeredSpace I) (g : X → ℝ), z ∈ seriesBox I M ∧ BoundedTilt μ P g (L+M/2) ∧
      squareEnergy μ (fun x => g x-centeredSeries B z x) ≤ ENNReal.ofReal (ε^2) := by
  refine ⟨centerCoefficients u,_,centerCoefficients_mem hu,hp.shift (coefficientMean_abs_le hu),
    squareEnergy_le_ofReal_sq_of_uniform ?_⟩
  filter_upwards [ha,h.2] with x hx hB
  change |f x-coefficientMean u-∑ i, (u i-coefficientMean u)*B i x| ≤ ε
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hB.2,mul_one,
    sub_sub_sub_cancel_right]
  exact hx

end NonparametricBayes
