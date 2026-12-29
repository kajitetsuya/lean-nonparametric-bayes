/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Semiparametric.OneStepTheorem
import EmpiricalProcess.Donsker.Characterization
import EmpiricalProcess.Donsker.GlivenkoCantelliEnvelope
import EmpiricalProcess.Probability.ConverseCLT

/-! # The one-step posterior for influence functions in a Donsker class
Yiu, Fong, Holmes, and Rousseau, JRSS-B 87 (2025), Assumption 1 (c) and Theorem 1, pp. 1032–1033. If the influence functions belong eventually to one Donsker class and converge uniformly in mean square, the empirical process at their differences from the limit is uniformly small in outer probability. The limit function does not have to belong to the class, and no integrability condition on an envelope is assumed. The class has to consist of measurable functions.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.OneStep

open FractionalPosterior BridgeLimit

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]

/-- The outer probability of a set of samples does not change on the space of infinite sequences. -/
theorem measure_canonLaw_preimage_eq_measure_pi (n : ℕ) (S : Set (Fin n → Z)) :
    canonLaw P ((fun ω (i : Fin n) => ω i) ⁻¹' S) = (Measure.pi fun _ : Fin n => P) S := by
  have h := (measurePreserving_seqInitTail P n).measure_preimage_equiv (S ×ˢ univ)
  rw [Measure.prod_prod,measure_univ,mul_one] at h
  rw [← h]
  refine congrArg _ ?_
  ext ω
  exact (and_iff_left trivial).symm

variable {Θ : ℕ → Type*} {ψ : ∀ n, Θ n → Z → ℝ} {ψ₀ : Z → ℝ} {H : ∀ n, Set (Θ n)} {F : Set (Z → ℝ)}

/-- Assumption 1 (b) and (c) imply Assumption 1 (c*), part (i). -/
theorem influence_donsker (hd : IsDonsker P F) (hf : ∀ f ∈ F, Measurable f) (hF : ∀ᶠ n in atTop, ∀ θ ∈ H n, ψ n θ ∈ F) (hψ₀ : MemLp ψ₀ 2 P)
    (hb : InfluenceDistance P ψ ψ₀ H) : InfluenceProcess P ψ ψ₀ H := by
  have hf₂ : ∀ f ∈ F, MemLp f 2 P := fun f h => hd.memLp_two h (hf f h)
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  obtain ⟨δ,hδ,hδ₁⟩ := (hd.variance_net_and_equicontinuous hf hf₂).2 (ε/2) (half_pos hε) (η/2) (ENNReal.half_pos hη.ne')
  have k₁ : Tendsto (fun s : ℝ => ENNReal.ofReal (s^2/(ε/2)^2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => ENNReal.ofReal (s^2/(ε/2)^2)) (𝓝 0) (𝓝 (ENNReal.ofReal (0^2/(ε/2)^2))) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0
    rw [zero_pow two_ne_zero,zero_div,ENNReal.ofReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have k₂ : Tendsto (fun s : ℝ => 4*s^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => 4*s^2) (𝓝 0) (𝓝 (4*0^2)) := (by fun_prop : Continuous fun s : ℝ => 4*s^2).tendsto 0
    rw [zero_pow two_ne_zero,mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨s,⟨hs₁,hs₂⟩,hs⟩ := (((k₁.eventually_le_const (ENNReal.half_pos hη.ne')).and (k₂.eventually_lt_const hδ)).and self_mem_nhdsWithin).exists
  by_cases hg : ∃ g ∈ F, ∫ z, (g z-ψ₀ z)^2 ∂P ≤ s^2
  · obtain ⟨g,hgF,hg⟩ := hg
    have hl : MemLp (fun z => g z-ψ₀ z) 2 P := (hf₂ g hgF).sub hψ₀
    filter_upwards [hδ₁,hF,hb s hs,eventually_gt_atTop 0] with n h₁ h₂ h₃ hn
    have hn₀ : (0:ℝ) < n := by positivity
    have hr : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn₀
    have hr₂ : √(n:ℝ)*√n = n := Real.mul_self_sqrt hn₀.le
    have h₄ :=
        BoundedMeans.coordinate_tail_le (P := P) (n := n) (Y := fun _ z => g z-ψ₀ z) (v := n*s^2)
          (fun _ => hl) (by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ hn₀.le
      have h := variance_le_expectation_sq (μ := P) hl.aestronglyMeasurable
      exact h.trans hg) (show 0 < ε/2*√n by positivity)
    have e₁ : n*s^2/(ε/2*√n)^2 = s^2/(ε/2)^2 := by
      rw [mul_pow,sq √(n:ℝ),hr₂]
      field_simp
    rw [e₁] at h₄
    let A : Set (Fin n → Z) := {x | ∃ f ∈ F, ∃ g ∈ F, Var[f-g;P] < δ ∧ ε/2 < |empProc P (f-g) x|}
    have h₅ : (Measure.pi fun _ : Fin n => P) A ≤ η/2 :=
        (measure_canonLaw_preimage_eq_measure_pi n A).symm.trans_le h₁
    refine (measure_mono fun x hx => ?_).trans ((measure_union_le A _).trans ((add_le_add h₅ (h₄.trans hs₁)).trans_eq (ENNReal.add_halves η)))
    by_contra hc
    obtain ⟨hc₁,hc₂⟩ := not_or.mp hc
    refine hx fun θ hθ => ?_
    have m₁ : MemLp (fun z => ψ n θ z-ψ₀ z) 2 P := (hf₂ _ (h₂ θ hθ)).sub hψ₀
    have m₂ : MemLp (ψ n θ-g) 2 P := (hf₂ _ (h₂ θ hθ)).sub (hf₂ g hgF)
    have hv : Var[ψ n θ-g;P] < δ := by
      refine (variance_le_expectation_sq m₂.aestronglyMeasurable).trans_lt (lt_of_le_of_lt ?_ hs₂)
      have h : ∫ z, (ψ n θ z-g z)^2 ∂P ≤ ∫ z, (2*(ψ n θ z-ψ₀ z)^2+2*(g z-ψ₀ z)^2) ∂P :=
        integral_mono m₂.integrable_sq ((m₁.integrable_sq.const_mul 2).add (hl.integrable_sq.const_mul 2)) fun z => by
          dsimp only
          nlinarith [sq_nonneg (ψ n θ z-ψ₀ z+(g z-ψ₀ z))]
      rw [integral_add (m₁.integrable_sq.const_mul 2) (hl.integrable_sq.const_mul 2),integral_const_mul,integral_const_mul] at h
      have h₆ := h₃ θ hθ
      change ∫ z, (ψ n θ z-g z)^2 ∂P ≤ _
      linarith
    have h₆ : |empProc P (ψ n θ-g) x| ≤ ε/2 := not_lt.mp fun h => hc₁ ⟨_,h₂ θ hθ,g,hgF,hv,h⟩
    have h₇ : |∑ i, (g (x i)-ψ₀ (x i))-n*∫ z, (g z-ψ₀ z) ∂P| ≤ ε/2*√n := by
      have h : |∑ i, (g (x i)-ψ₀ (x i))-∑ _i : Fin n, ∫ z, (g z-ψ₀ z) ∂P| ≤ ε/2*√n := (not_le.mp fun h => hc₂ h).le
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h
    have h₈ : |∑ i, (ψ n θ (x i)-g (x i))-n*∫ z, (ψ n θ z-g z) ∂P| ≤ ε/2*√n := by
      have e : ∑ i, (ψ n θ (x i)-g (x i))-n*∫ z, (ψ n θ z-g z) ∂P = √n*empProc P (ψ n θ-g) x := by
        unfold empProc
        rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,Finset.sum_sub_distrib (f := fun i => (ψ n θ-g) (x i)),Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul]
        rfl
      rw [e,abs_mul,abs_of_pos hr,mul_comm]
      exact mul_le_mul_of_nonneg_right h₆ hr.le
    have e₂ : ∫ z, (ψ n θ z-ψ₀ z) ∂P = ∫ z, (ψ n θ z-g z) ∂P+∫ z, (g z-ψ₀ z) ∂P := by
      have h := integral_add (m₂.integrable one_le_two) (hl.integrable one_le_two)
      refine Eq.trans ?_ h
      exact integral_congr_ae (ae_of_all _ fun z => (sub_add_sub_cancel _ _ _).symm)
    have e₃ : ∑ i, (ψ n θ (x i)-ψ₀ (x i)) = ∑ i, (ψ n θ (x i)-g (x i))+∑ i, (g (x i)-ψ₀ (x i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (sub_add_sub_cancel _ _ _).symm
    change |∑ i, (ψ n θ (x i)-ψ₀ (x i))-n*∫ z, (ψ n θ z-ψ₀ z) ∂P| ≤ ε*√n
    rw [e₂,e₃]
    rw [abs_le] at h₇ h₈ ⊢
    constructor <;> linarith [h₇.1,h₇.2,h₈.1,h₈.2]
  · filter_upwards [hF,hb s hs] with n h₂ h₃
    refine le_trans (le_of_eq ?_) (zero_le (a := η))
    refine (congrArg _ (eq_empty_of_forall_notMem fun x hx => ?_)).trans measure_empty
    exact hx fun θ hθ => (hg ⟨_,h₂ θ hθ,h₃ θ hθ⟩).elim

variable [∀ n, MeasurableSpace (Θ n)] {χ : ∀ n, Θ n → ℝ} {χ₀ : ℝ}

/-- Theorem 1 of Yiu, Fong, Holmes, and Rousseau under Assumption 1 (a), (b), and (c). -/
theorem one_step_bernstein_von_mises_of_donsker {G : ∀ p : Σ n : ℕ, Fin n → Z, Measure (Θ p.1)}
    [∀ p, IsProbabilityMeasure (G p)]
    {Q : (Σ n : ℕ, Fin n → Z) → Measure (ProbabilityMeasure Z)} [∀ p, IsProbabilityMeasure (Q p)]
    (hQ : ∀ᶠ p in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => P), IsDirichletProcess (∑ i, Measure.dirac (p.2 i)) (Q p))
    (hχ : ∀ n, Measurable (χ n)) (hψ : ∀ n, Measurable (Function.uncurry (ψ n))) (hψ₁ : ∀ n, ∀ θ ∈ H n, MemLp (ψ n θ) 2 P)
    (hψ₀ : Measurable ψ₀) (hψ₂ : MemLp ψ₀ 2 P) (h₀ : ∫ z, ψ₀ z ∂P = 0) (hH : ∀ n, MeasurableSet (H n))
    (hmass : Tendsto (fun p : Σ n : ℕ, Fin n → Z => G p (H p.1)) (outerLimit atTop fun n => Measure.pi fun _ : Fin n => P) (𝓝 1))
    (ha : NoBias P χ χ₀ ψ H) (hb : InfluenceDistance P ψ ψ₀ H) (hd : IsDonsker P F) (hf : ∀ f ∈ F, Measurable f)
    (hF : ∀ᶠ n in atTop, ∀ θ ∈ H n, ψ n θ ∈ F) :
    Tendsto (fun p : Σ n : ℕ, Fin n → Z => law ((G p).prod (Q p))
      (((measurable_corrected (hχ p.1) (hψ p.1)).sub_const (χ₀+empirical ψ₀ p.2)).const_mul √p.1))
      (outerLimit atTop fun n => Measure.pi fun _ : Fin n => P) (𝓝 (centered (∫ z, ψ₀ z^2 ∂P).toNNReal)) :=
  one_step_bernstein_von_mises hQ hχ hψ hψ₁ hψ₀ hψ₂ h₀ hH hmass ha hb (influence_donsker hd hf hF hψ₂ hb)

end NonparametricBayes.OneStep
