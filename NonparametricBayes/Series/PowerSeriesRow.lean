/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Series.SeriesTransfer
public import NonparametricBayes.Series.ApproximationCost
public import NonparametricBayes.Series.SeriesLeakage

/-! # Polynomial numerical hypotheses for finite series
GV (2017), Theorem 10.21, pp. 291–292. This interface
records precisely the radii at which the conditional laws
are used. Constants A and L can differ for the lower and
upper dimension tails. The exponents need no ordering once
the two approximation and entropy budgets are available.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Real Topology
namespace NonparametricBayes
open Hellinger Real

/-- The hypotheses of the finite series theorem in polynomial form: rates for the prior on
dimensions and coefficients, for the approximation, and for the sieve. -/
def PolynomialSeries {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (V : Type*) (q n : ℕ) (P : Measure X) (K : Kernel Θ X) (prior : Measure Θ)
    (S : Set Θ) (loss : Θ → ℝ) (ε r b k a c A L C B ξ κ : ℝ) : Prop :=
  ∃ (p : ℕ → ℝ≥0∞) (Q : ∀ j, Measure (Fin j → ℝ)) (G : Measure (Fin q → ℝ))
    (g : ∀ j, (Fin j → ℝ) → V) (f : V → (Fin q → ℝ) → Θ)
    (T : Set (Fin q → ℝ)) (truth : V) (z : Fin q → ℝ) (d : V → V → ℝ)
    (l J : ℕ) (x : Fin l → ℝ) (M R t s : ℝ) (e : Θ → Θ → ℝ),
    (∑' j, p j) = 1 ∧ (∀ j, IsProbabilityMeasure (Q j)) ∧ IsProbabilityMeasure G ∧
    (∀ j, Measurable (Function.uncurry (emitSeries g f j))) ∧
    prior = seriesMixture p Q G (emitSeries g f) ∧ S = seriesSieve (emitSeries g f) J M T ∧
    3 ≤ l ∧ 3 ≤ J ∧ 1 ≤ M ∧
    (∀ u v w, d u w ≤ d u v+d v w) ∧
    (∀ j : ℕ, ∀ u v, d (g j u) (g j v) ≤ (j:ℝ)^k*√(squareError u v)) ∧
    d truth (g l x) ≤ ε ∧
    seriesApproxAmount l ε t ≤ B*(n*ε^2) ∧
    J*log (seriesBase J n M r) ≤ B*(n*r^2) ∧
    b*(n*ε^2) ≤ J*(log J)^s ∧ log J+b*(n*ε^2) ≤ R ∧
    layerDecay (A*l*(log l)^t) ≤ p l ∧
    layerDecay (C*l*(-log (ε/(l:ℝ)^k/√(l:ℝ)))) ≤
      Q l (seriesCube x (ε/(l:ℝ)^k/√(l:ℝ))) ∧
    dimensionTail p J ≤ layerDecay (L*J*(log J)^s) ∧
    (∀ j ≤ J, Q j (seriesCube 0 M)ᶜ ≤ (j:ℝ≥0∞)*layerDecay R) ∧
    layerDecay (n*ε^2) ≤ G {y | euclideanGap y z < ε} ∧
    (∀ u ∈ T, ∀ v ∈ T, euclideanGap u v ≤ exp (n*r^2)) ∧
    G Tᶜ ≤ layerDecay (b*(n*ε^2)) ∧
    (∀ w, d truth w ≤ 2*ε → ∀ y, euclideanGap y z < ε →
      kl P (K (f w y)) ≤ ENNReal.ofReal (C*n*((d truth w)^2+(euclideanGap y z)^2))) ∧
    (∀ j ≤ J, ∀ u v : Fin j → ℝ, ∀ y ∈ T, ∀ y' ∈ T,
      (∀ i, |u i| ≤ M) → (∀ i, |v i| ≤ M) →
      e (f (g j u) y) (f (g j v) y') ≤
        C*(n:ℝ)^c*((d (g j u) (g j v))^a + (euclideanGap y y')^a)) ∧
    (∀ u v, 0 ≤ d u v) ∧ SeriesLocalTests P K S loss e n r ξ κ

theorem PolynomialSeries.seriesRow_budget {Θ X V : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    {q n : ℕ} {P : Measure X} {K : Kernel Θ X} {prior : Measure Θ}
    {S : Set Θ} {loss : Θ → ℝ} {ε r b k a c A L C B ξ κ D F : ℝ}
    (h : PolynomialSeries V q n P K prior S loss ε r b k a c A L C B ξ κ)
    (hn : 0 < n) (he : 0 < ε) (her : ε ≤ r) (hr : r ≤ 1) (hb : 0 ≤ b)
    (hv : 1 ≤ (n:ℝ)*ε^2) (hk : 0 ≤ k) (ha : 0 < a) (hc : 0 ≤ c)
    (hA : 0 ≤ A) (hL : 0 < L) (hC : 0 ≤ C) (hξ : 0 < ξ)
    (hD : 0 < D) (hF : 0 < F) (hKL : 5*C ≤ D)
    (hw : (A+C*(k+1/2+1))*B+1 ≤ D)
    (hE : entropyFactor q k ((c+2)/a) B ≤ F) (hN : 2*C < ξ*n) :
    SeriesRow (Fin q → ℝ) V P K prior S loss r (D*(n*ε^2)) (F*(n*r^2))
      (leakFactor L D b) (κ/(6*F)) := by
  obtain ⟨p,Q,G,g,f,T,v,z,d,l,J,x,M,R,t,s,e,hp,hQ,hG,hf,hprior,hS,
    hl,hJ,hM,htri,hg,hx,ham,hent,htr,hR,hp₀,hq,hpt,hqt,hg₀,hT,hgt,
    hkl,hstat,hd',htest⟩ := h
  let U := seriesBase J n M r
  have hr' := he.trans_le her
  obtain ⟨h₁,h₂,h₃,h₄⟩ := seriesBase_bounds hJ hn hM hr' hr
  have hu : 3 ≤ U := le_trans (by exact_mod_cast hJ : (3:ℝ) ≤ J) h₁
  have hu₀ : 0 < U := by linarith
  have hj : 0 < J := by omega
  have hl' : 0 < l := by omega
  have hv' : 1 ≤ (n:ℝ)*r^2 := hv.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le her 2) (Nat.cast_nonneg _))
  have ht := (leakFactor_cost_le (L := L) hD hb hv).2
  refine ⟨p,Q,G,g,f,T,{y | euclideanGap y z < ε},v,d,l,x,ε,(l:ℝ)^k,
    J,M,coefficientWidth a c k U,√(J:ℝ)*coefficientWidth a c k U,
    functionWidth a c U,nuisanceCost q (n*r^2) ((c+2)/a) U,2*C*r/n,
    euclideanGap,e,hp,hQ,hG,hf,hprior,hS,he.le,by positivity,hx,?_,
    kl_le_ofReal_sq hC hKL he (hd' v) hkl,
    series_witness_cost_le hl hA hC hk he (her.trans hr) hp₀ hq hg₀ ham
      (mul_le_mul_of_nonneg_right hw (by positivity)),
    dimensionTail_le_layerDecay hL hD hb hv htr hpt,?_,hgt.trans (layerDecay_antitone ht),
    coefficientWidth_pos hu₀ _ _ _,le_rfl,?_,?_,?_,htest.sieveTests_two_mul_div hr' hξ hF hn hN⟩
  · intro y
    have heq : squareError x y = squareError y x :=
      Finset.sum_congr rfl fun i _ => by ring
    exact (htri v (g l x) (g l y)).trans (add_le_add le_rfl (by rw [← heq];exact hg l x y))
  · intro j hj'
    exact (hqt j hj').trans ((series_coefficient_tail_le hj' hj hR).trans (layerDecay_antitone ht))
  · exact hasCells_nuisance (zero_le_one.trans hv') (by positivity : 0 ≤ (c+2)/a)
      (by linarith : 1 ≤ U) hT
  · exact series_entropy_budget_le hu hj h₁ (zero_le_one.trans hM) h₂ ha hc hk hv' hent hE
  intro j hj' u w y hy y' hy' hu' hw' hgap hη
  exact series_statistical_diameter_le ha hc hk hC hn hj' h₁ h₄ h₃ hr' (hd' _ _) (sqrt_nonneg _)
    (hstat j hj' u w y hy y' hy' hu' hw')
    ((hg j u w).trans (mul_le_mul_of_nonneg_left hgap (by positivity))) hη

end NonparametricBayes
