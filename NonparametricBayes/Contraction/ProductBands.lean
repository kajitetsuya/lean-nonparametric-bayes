/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Contraction.ShiftedProductTest
public import NonparametricBayes.Contraction.HellingerTriangle
public import NonparametricBayes.Contraction.BandContraction

/-! # The independent-product local testing budget
GV (2017), Theorem 8.23, p. 209. Retain 1/36 in the entropy
radius and 1/4 in the log prior ratio. The covering condition is
used at three times the inner band radius.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace NonparametricBayes

theorem product_band_costs {ι Θ : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Θ]
    {P M : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] [∀ i, SigmaFinite (M i)]
    (hp : ∀ i, P i ≪ M i)
    {K : Θ → Measure (∀ i, X i)} (q : Θ → ∀ i, Measure (X i))
    [∀ θ i, IsProbabilityMeasure (q θ i)]
    {S W : Set Θ} {ν : Measure Θ}
    (hK : ∀ θ ∈ S, K θ = Measure.pi (q θ)) (hq : ∀ θ ∈ S, ∀ i, q θ i ≪ M i)
    {r : ℝ} (hr : 0 < r) {J : ℕ} (hJ : 1 ≤ J)
    (hn : ∀ s > r, ∃ F : Finset Θ, (F.card:ℝ) ≤ exp (Fintype.card ι*r^2) ∧
      StrictNet {θ ∈ S | averageHellinger P (q θ) < s}
        (fun θ η => averageHellinger (q θ) (q η)) (s/36) F)
    (hm : ∀ j : ℕ, J ≤ j →
      ν (band S (fun θ => averageHellinger P (q θ)) (j*r)) ≤
        ν W * ENNReal.ofReal (exp (Fintype.card ι*r^2*j^2/4))) :
    BandCosts (Measure.pi P) K ν W S (fun θ => averageHellinger P (q θ))
      r (Fintype.card ι*r^2) (1/432) J := by
  intro j hj
  let s := (j:ℝ)*r
  let A := band S (fun θ => averageHellinger P (q θ)) s
  have h1 : r ≤ s := le_mul_of_one_le_left hr.le (by exact_mod_cast hJ.trans hj)
  have hs : 0 < s := hr.trans_le h1
  obtain ⟨F,hF,hcov⟩ := hn (3*s) (by linarith)
  have hnet : StrictNet A (fun θ η => averageHellinger (q θ) (q η)) (s/6/2) F := by
    rw [show s/6/2 = 3*s/36 by ring]
    exact fun θ hθ => hcov θ ⟨hθ.1,hθ.2.2.trans_lt (by linarith)⟩
  let u := (Fintype.card ι:ℝ)*s^2/72
  let b := ENNReal.ofReal (exp (-(19*Fintype.card ι*s^2/72)))
  have ht : Testable (Measure.pi P) K A (F.card * layerDecay u) b := by
    refine testable_of_external_net (e := fun θ η => averageHellinger (q θ) (q η))
      le_rfl hnet ?_ ?_
    · intro y _ x _ z _
      rw [averageHellinger_symm (q y) (q x)]
      exact average_triangle _ _ _
    intro x hx
    exact testable_shifted_product_test hp (hq x hx.1) q
      (fun z hz => hK z (by exact hz.1.1)) (fun z hz => hq z (by exact hz.1.1)) hs hx.2.1.le
      (fun z hz => (averageHellinger_symm (q z) (q x)).trans_le hz.2.le)
  refine ⟨F.card,b,hF,?_,?_⟩
  · rw [show 6*(1/432)*(Fintype.card ι*r^2)*(j:ℝ)^2 = u by unfold u s;ring]
    exact ht
  refine (mul_le_mul' le_rfl (hm j hj)).trans ?_
  unfold b
  rw [mul_left_comm,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  unfold s
  linarith [show 0 ≤ (Fintype.card ι:ℝ)*r^2*j^2 by positivity]

end NonparametricBayes
