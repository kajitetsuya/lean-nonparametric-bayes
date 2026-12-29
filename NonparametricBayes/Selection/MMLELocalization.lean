/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Selection.MMLEScales

/-! # Marginal likelihood localization with internal covers
Rousseau and Szabó, arXiv:1504.04814v3, Theorem 2.1,
PDF pp. 7–9, proof pp. 23–25. Use the prior upper bound
and the uniform envelope bound separately for each center.
The support of the numerator is unrestricted in this step.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal Topology
namespace NonparametricBayes

section
variable {X Θ Λ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- A finite mesh in the excluded region. In the source, take
I = n ε₀², W = w² I, Uᵢ = n εᵢ², and rᵢ = cᵢ εᵢ.
Only the inequalities used by the proof are imposed. -/
def ExclusionGrid (P : Measure X) (prior : Λ → Measure Θ) (w : X → Θ → ℝ≥0∞)
    (D : Set Λ) (c B W L H : ℝ) :=
  ∃ (k : ℕ) (a : Fin k → Λ) (S N : Fin k → Set Θ) (g : Fin k → X → Θ → ℝ≥0∞)
      (d : Θ → ℝ) (e : Θ → Θ → ℝ) (ζ m : ℝ) (r U : Fin k → ℝ),
    log k ≤ H ∧ 0 ≤ ζ ∧ 0 ≤ m ∧ Measurable d ∧
    (∀ i, Measurable (Function.uncurry (g i))) ∧ (∀ i, MeasurableSet (S i)) ∧
    (∀ i, MeasurableSet (N i)) ∧
    (∀ i, L ≤ U i ∧ prior (a i) (N i) ≤ layerDecay (U i/B)) ∧
    (∀ i, ∀ θ ∈ S i ∩ N i, envelopeLaw P (g i) θ univ ≤ ENNReal.ofReal (exp (U i/(2*B)))) ∧
    (∀ i, (∫⁻ θ in (S i)ᶜ, envelopeLaw P (g i) θ univ ∂prior (a i)) ≤ layerDecay W) ∧
    (∀ i, 0 < r i ∧ c*W ≤ m*(r i)^2) ∧
    (∀ i, ∀ θ ∈ S i, θ ∉ N i → r i < d θ) ∧
    (∀ i, TransportBands P (envelopeLaw P (g i)) (S i) d e ζ m (r i)) ∧
    ∀ b ∈ D, ∃ (i : Fin k) (ψ : Θ → Θ), Measurable ψ ∧
      prior b = (prior (a i)).map ψ ∧ ∀ x θ, w x (ψ θ) ≤ g i x θ

theorem ExclusionGrid.evidenceMesh_marginal {P : Measure X} [IsProbabilityMeasure P]
    {prior : Λ → Measure Θ} [∀ i, IsProbabilityMeasure (prior i)]
    {w : X → Θ → ℝ≥0∞} {D : Set Λ} {c B W L H t : ℝ}
    (h : ExclusionGrid P prior w D c B W L H) (hw : Measurable (Function.uncurry w))
    (hb : 0 < B) (ht : 1 ≤ t) (hh : H ≤ t/4) (hl : t ≤ L/(2*B))
    (hu : t ≤ W) (hc : 2*t ≤ c*W) :
    EvidenceMesh P (marginal prior w) D t := by
  obtain ⟨k,a,S,N,g,d,e,ζ,m,r,U,hk,hζ,hm,hd,hg,hs,hn,hp,h₁,h₂,hr,hsep,htest,hmap⟩ := h
  have hcard : (k:ℝ) ≤ exp (t/4) := by
    rcases Nat.eq_zero_or_pos k with h₀|h₀
    · subst k;rw [Nat.cast_zero];exact (exp_pos _).le
    exact entropy_le_quarter h₀ (hk.trans hh)
  have hv (i) := inner_envelope_price_le hb
    (hl.trans (div_le_div_of_nonneg_right (hp i).1 (by positivity))) (hp i).2
  exact bad_evidence_mesh hw hζ hm hd ht hcard a hg hs
    (fun i => ⟨(hr i).1,hc.trans (hr i).2⟩) htest
    (fun i => (h₂ i).trans (transport_decay_mono hu)) hn hsep
    (fun i => (hv i).2) (fun i => (hv i).1) h₁ hmap

end

theorem tendsto_mmle_oracleSet
    {X Θ Λ : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Θ n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {K : ∀ n, Kernel (Θ n) (X n)} [∀ n, IsMarkovKernel (K n)]
    {prior : ∀ n, Λ n → Measure (Θ n)} [∀ n a, IsProbabilityMeasure (prior n a)]
    {w : ∀ n, X n → Θ n → ℝ≥0∞} {D : ∀ n, Set (Λ n)} {best : ∀ n, X n → Λ n}
    {I v M H : ℕ → ℝ} {c B C : ℝ}
    (hsel : IsMarginalMaximizer prior w best)
    (hw : ∀ᶠ n in atTop, Measurable (Function.uncurry (w n)))
    (hI : Tendsto I atTop atTop) (hv : Tendsto v atTop atTop)
    (hm : ∀ᶠ n in atTop, 0 < M n)
    (hslow : Tendsto (fun n => v n/M n) atTop (𝓝 0))
    (hc : c ∈ Ioo (0:ℝ) 1) (hb : 0 < B)
    (hH : Tendsto (fun n => H n/((v n)^2*I n)) atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, ∃ a, AnchorBudget (P n) (K n) (prior n a) (w n) (C*I n))
    (hg : ∀ᶠ n in atTop, ExclusionGrid (P n) (prior n) (w n) (D n)ᶜ c B
      ((v n)^2*I n) ((M n)^2*I n) (H n)) :
    Tendsto (fun n => P n {x | best n x ∉ D n}) atTop (𝓝 0) := by
  obtain ⟨ht,hp⟩ := mmle_bad_scale hc.1 hc.2 hb hI hv hm hslow hH C
  refine tendsto_mmle_locates (K := K) hsel ht hw ?_ ?_
  · filter_upwards [ha,hp] with n hn h
    obtain ⟨a,hs⟩ := hn
    exact ⟨a,_,h.2.2.1,hs⟩
  filter_upwards [hg,hp,hw] with n hn h hw'
  exact hn.evidenceMesh_marginal hw' hb h.1 h.2.1 h.2.2.2.2 h.2.2.2.1 (by exact le_of_eq (by ring))

end NonparametricBayes
