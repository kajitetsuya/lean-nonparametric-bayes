/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SynthesisEnergy

/-! # Two-sided energy estimates from a localized dual system
GV (2017), Lemma E.6, pp. 552–553. The dual functions may
change sign. Their overlap and integral bounds control the
inverse inequality without an eigenvalue assumption.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
namespace NonparametricBayes
variable {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X}
    {B G : I → X → ℝ} {H T D : ℝ}

/-- The functions `G` are dual to the basis `B` in `L²(μ)`. -/
def DualBasis (μ : Measure X) (B G : I → X → ℝ) : Prop :=
  ∀ i j, (∫ x, G i x*B j x ∂μ) = if i = j then (1:ℝ) else 0

variable [IsFiniteMeasure μ]

theorem UnityBasis.integrable_product (h : UnityBasis μ B) (hg : LocalizedFamily μ G H T)
    (i j : I) : Integrable (fun x => G i x*B j x) μ := by
  refine (hg.integrable i).mul_bdd (h.1 j).aestronglyMeasurable (c := 1) ?_
  filter_upwards [h.2] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (hx.1 j)]
  exact (Finset.single_le_sum (f := fun k => B k x) (fun k _ => hx.1 k)
    (Finset.mem_univ j)).trans_eq hx.2

theorem DualBasis.integrable_basisSeries_and_integral_basisSeries_eq (hd : DualBasis μ B G)
    (h : UnityBasis μ B)
    (hg : LocalizedFamily μ G H T) (u : I → ℝ) (i : I) :
    Integrable (fun x => G i x*basisSeries B u x) μ ∧
    (∫ x, G i x*basisSeries B u x ∂μ) = u i := by
  have hi (j : I) : Integrable (fun x => u j*(G i x*B j x)) μ :=
    (h.integrable_product hg i j).const_mul _
  simp only [basisSeries,Finset.mul_sum,mul_left_comm (G i _) (u _)]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp [integral_const_mul,hd i]

theorem DualBasis.pairing (hd : DualBasis μ B G) (h : UnityBasis μ B)
    (hg : LocalizedFamily μ G H T) (u : I → ℝ) :
    Integrable (fun x => basisSeries G u x*basisSeries B u x) μ ∧
    (∫ x, basisSeries G u x*basisSeries B u x ∂μ) = ∑ i, (u i)^2 := by
  have hi (i : I) : Integrable (fun x => u i*(G i x*basisSeries B u x)) μ :=
    (hd.integrable_basisSeries_and_integral_basisSeries_eq h hg u i).1.const_mul _
  have he (x : X) : basisSeries G u x*basisSeries B u x =
      ∑ i, u i*(G i x*basisSeries B u x) := by
    rw [basisSeries,Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _
      => by rw [integral_const_mul,
        (hd.integrable_basisSeries_and_integral_basisSeries_eq h hg u i).2,pow_two]

omit [IsFiniteMeasure μ] in
theorem dual_energy_le {f g : X → ℝ} {s K : ℝ} (hk : 0 < K)
    (hf : Integrable (fun x => f x^2) μ) (hg : Integrable (fun x => g x^2) μ)
    (hi : Integrable (fun x => g x*f x) μ) (he : (∫ x, g x*f x ∂μ) = s)
    (ht : (∫ x, g x^2 ∂μ) ≤ K*s) :
    s ≤ K*(∫ x, f x^2 ∂μ) := by
  have hm : (∫ x, 2*K*(g x*f x) ∂μ) ≤ ∫ x, g x^2+K^2*f x^2 ∂μ :=
    integral_mono (hi.const_mul _) (hg.add (hf.const_mul _)) fun x => by
      nlinarith [sq_nonneg (g x-K*f x)]
  rw [integral_const_mul,he,integral_add hg (hf.const_mul _),integral_const_mul] at hm
  exact le_of_mul_le_mul_left (by linarith) hk

theorem DualBasis.stableBasis_stable [Nonempty I] (h : DualBasis μ B G) (hb : UnityBasis μ B)
    (hg : LocalizedFamily μ G H T) (hh : 0 ≤ H) (hd : 0 < D)
    (ht : H*T ≤ D*Fintype.card I)
    (hm : ∀ i, (∫ x, |B i x| ∂μ) ≤ D/Fintype.card I) :
    StableBasis μ B D := by
  intro u
  obtain ⟨hf,hf'⟩ := (hb.localizedFamily_localized hm).sq zero_le_one u
  obtain ⟨hi,hi'⟩ := hg.sq hh u
  obtain ⟨hp,hp'⟩ := h.pairing hb hg u
  have hl := dual_energy_le (by positivity : 0 < D*Fintype.card I) hf hi hp hp'
    (hi'.trans (mul_le_mul_of_nonneg_right ht (by positivity)))
  rw [squareEnergy_eq_of_integrable hf]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    exact hf'.trans_eq (by ring)
  rw [← ENNReal.ofReal_mul hd.le]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  exact hl.trans_eq (by ring)

end NonparametricBayes
