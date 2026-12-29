/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.OneStepLimit
public import NonparametricBayes.Semiparametric.IntegrableMeans
public import NonparametricBayes.Semiparametric.SquareSums
public import NonparametricBayes.Semiparametric.OuterMaps

/-! # The Bernstein–von Mises theorem for the one-step posterior
Yiu, Fong, Holmes, and Rousseau, JRSS-B 87 (2025), Assumption 1 and Theorem 1, pp. 1032–1033. The assumptions are (a), (b), the first part of (c*), and regularity conditions that the source leaves implicit. The function `ψ₀` has mean zero and a finite second moment, the influence functions are square integrable on the sets `H n`, and the functional and the influence functions are measurable in the parameter and the observation. The second part of (c*), which bounds the envelopes of the influence functions, is not needed. If the empirical process is uniformly small on a class of functions with small second moments, a symmetrization argument shows that the sample averages of their squares are uniformly small. The variance under the Bayesian bootstrap is then uniformly small as well. The initial posterior can be any probability measure that depends on the sample, as the source remarks on p. 1034. Here it does not have to be measurable in the sample. The model is an arbitrary measurable parameter space that can change with the sample size. The function `ψ₀` does not have to be an efficient influence function. The supplement of the source, which contains its proof, was not consulted.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.OneStep

open LaplaceTransform BridgeLimit FractionalPosterior

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {Θ : ℕ → Type*} {χ : ∀ n, Θ n → ℝ} {χ₀ : ℝ}
  {ψ : ∀ n, Θ n → Z → ℝ} {ψ₀ : Z → ℝ} {H : ∀ n, Set (Θ n)}

/-- Assumption 1 (a). The second-order bias is uniformly of smaller order than the inverse square root of the sample size. -/
def NoBias (P : Measure Z) (χ : ∀ n, Θ n → ℝ) (χ₀ : ℝ) (ψ : ∀ n, Θ n → Z → ℝ) (H : ∀ n, Set (Θ n)) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ θ ∈ H n, |√n*(χ₀-χ n θ-∫ z, ψ n θ z ∂P)| ≤ ε

/-- Assumption 1 (b). The influence functions converge uniformly in mean square. -/
def InfluenceDistance (P : Measure Z) (ψ : ∀ n, Θ n → Z → ℝ) (ψ₀ : Z → ℝ) (H : ∀ n, Set (Θ n)) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ θ ∈ H n, ∫ z, (ψ n θ z-ψ₀ z)^2 ∂P ≤ ε^2

/-- Assumption 1 (c*), part (i). The empirical process at the differences of the influence functions is uniformly small in outer probability. -/
def InfluenceProcess (P : Measure Z) (ψ : ∀ n, Θ n → Z → ℝ) (ψ₀ : Z → ℝ) (H : ∀ n, Set (Θ n)) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ p : Σ n : ℕ, Fin n → Z in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => P), ∀ θ ∈ H p.1,
    |∑ i, (ψ p.1 θ (p.2 i)-ψ₀ (p.2 i))-p.1*∫ z, (ψ p.1 θ z-ψ₀ z) ∂P| ≤ ε*√p.1

/-- The influence functions converge uniformly in mean square over the sample. No envelope is needed. -/
theorem eventually_empirical_le (hψ : ∀ n, ∀ θ ∈ H n, MemLp (ψ n θ) 2 P) (hψ₀ : MemLp ψ₀ 2 P)
    (hb : InfluenceDistance P ψ ψ₀ H)
    (hc : InfluenceProcess P ψ ψ₀ H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Σ n : ℕ, Fin n → Z in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => P), ∀ θ ∈ H p.1,
      empirical (fun z => (ψ p.1 θ z-ψ₀ z)^2) p.2 ≤ ε := by
  obtain ⟨κ,hκ,hκε⟩ : ∃ κ : ℝ, 0 < κ ∧ 65*κ^2 ≤ ε := ⟨√(ε/65),sqrt_pos.mpr (by positivity),by rw [sq_sqrt (by positivity)]; linarith⟩
  have h₁ := ENNReal.Tendsto.const_mul (a := 48) (hc κ hκ) (Or.inr (by finiteness))
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (.of_forall fun _ => bot_le) ?_
  filter_upwards [hb (κ/2) (half_pos hκ),eventually_gt_atTop 0] with n h₂ hn
  have hn₀ : (0:ℝ) < n := by positivity
  let μ := Measure.pi fun _ : Fin n => P
  set D : Set (Fin n → Z) := {x | (⟨n,x⟩ : Σ n : ℕ, Fin n → Z) ∉ {p : Σ n : ℕ, Fin n → Z | ∀ θ ∈ H p.1,
    |∑ i, (ψ p.1 θ (p.2 i)-ψ₀ (p.2 i))-p.1*∫ z, (ψ p.1 θ z-ψ₀ z) ∂P| ≤ κ*√p.1}} with hD
  let m : H n → ℝ := fun θ => ∫ z, (ψ n θ z-ψ₀ z) ∂P
  let g : H n → Z → ℝ := fun θ z => ψ n θ z-ψ₀ z-m θ
  have hl (θ : H n) : MemLp (fun z => ψ n θ z-ψ₀ z) 2 P := (hψ n θ θ.2).sub hψ₀
  have hv (θ : H n) : (∫ z, g θ z^2 ∂P)+m θ^2 ≤ (κ/2)^2 := by
    have h₃ := variance_eq_sub (hl θ)
    rw [variance_eq_integral (hl θ).aestronglyMeasurable.aemeasurable] at h₃
    simp only [Pi.pow_apply] at h₃
    have h₄ := h₂ θ θ.2
    change (∫ z, (ψ n θ z-ψ₀ z-∫ y, (ψ n θ y-ψ₀ y) ∂P)^2 ∂P)+(∫ y, (ψ n θ y-ψ₀ y) ∂P)^2 ≤ _
    linarith
  have hv₀ (θ : H n) : 0 ≤ ∫ z, g θ z^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hr : √(n:ℝ)^2 = n := sq_sqrt hn₀.le
  obtain ⟨M,_,hM₁,hM₂⟩ :=
      SignCube.exists_square_sums (F := P) (g := g) (K := κ*√n)
        (fun θ => (hl θ).sub (memLp_const _)) (fun θ => by
      change ∫ z, (ψ n θ z-ψ₀ z-m θ) ∂P = 0
      rw [integral_sub ((hl θ).integrable one_le_two) (integrable_const _),integral_const,probReal_univ,one_smul]
      exact sub_self _) (by positivity) (fun θ => by
      have h₃ := mul_le_mul_of_nonneg_left (hv θ) hn₀.le
      rw [mul_pow,hr]
      nlinarith [mul_nonneg hn₀.le (sq_nonneg (m θ))]) (G := (toMeasurable μ D)ᶜ) (measurableSet_toMeasurable _ _).compl (fun x hx θ => by
      have h₃ := not_not.mp (fun h => hx (subset_toMeasurable _ _ h) : x ∉ D) θ θ.2
      change |∑ i, (ψ n θ (x i)-ψ₀ (x i)-m θ)| ≤ _
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact h₃)
  rw [compl_compl,measure_toMeasurable] at hM₁
  refine (measure_mono (t := M) fun x hx => ?_).trans hM₁
  by_contra hx₁
  refine hx fun θ hθ => ?_
  have h₃ := hM₂ x hx₁ ⟨θ,hθ⟩
  have h₄ : ∀ i, (ψ n θ (x i)-ψ₀ (x i))^2 ≤ 2*g ⟨θ,hθ⟩ (x i)^2+2*m ⟨θ,hθ⟩^2 := fun i => by
    have e : ψ n θ (x i)-ψ₀ (x i) = g ⟨θ,hθ⟩ (x i)+m ⟨θ,hθ⟩ := (sub_add_cancel _ _).symm
    rw [e]
    nlinarith [sq_nonneg (g ⟨θ,hθ⟩ (x i)-m ⟨θ,hθ⟩)]
  have h₅ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h₄ i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₅
  rw [mul_pow,hr] at h₃
  change (n:ℝ)⁻¹*∑ i, (ψ n θ (x i)-ψ₀ (x i))^2 ≤ ε
  rw [inv_mul_le_iff₀ hn₀]
  nlinarith [hv ⟨θ,hθ⟩,hv₀ ⟨θ,hθ⟩]

/-- The one-step estimates at the posterior draws are uniformly close to the center `χ₀+empirical ψ₀` in outer probability. -/
theorem eventually_bias_le (hψ : ∀ n, ∀ θ ∈ H n, MemLp (ψ n θ) 2 P) (hψ₀ : MemLp ψ₀ 2 P)
    (h₀ : ∫ z, ψ₀ z ∂P = 0) (ha : NoBias P χ χ₀ ψ H)
    (hc : InfluenceProcess P ψ ψ₀ H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Σ n : ℕ, Fin n → Z in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => P), ∀ θ ∈ H p.1,
      |√p.1*(χ p.1 θ+empirical (ψ p.1 θ) p.2-(χ₀+empirical ψ₀ p.2))| ≤ ε := by
  filter_upwards [hc (ε/2) (half_pos hε),OuterMaps.tendsto_index.eventually (ha (ε/2) (half_pos hε)),
    OuterMaps.tendsto_index.eventually (eventually_gt_atTop 0)] with p h₁ h₂ hn θ hθ
  have hn₀ : (0:ℝ) < p.1 := by exact_mod_cast hn
  have hr : 0 < √(p.1:ℝ) := sqrt_pos.mpr hn₀
  have hr₂ : √(p.1:ℝ)*√p.1 = p.1 := mul_self_sqrt hn₀.le
  have h₃ := h₁ θ hθ
  have h₄ := h₂ θ hθ
  have h₅ : ∫ z, (ψ p.1 θ z-ψ₀ z) ∂P = ∫ z, ψ p.1 θ z ∂P := by
    rw [integral_sub ((hψ _ θ hθ).integrable one_le_two) (hψ₀.integrable one_le_two),h₀,sub_zero]
  rw [h₅] at h₃
  have e : √(p.1:ℝ)*(χ p.1 θ+empirical (ψ p.1 θ) p.2-(χ₀+empirical ψ₀ p.2)) =
      (∑ i, (ψ p.1 θ (p.2 i)-ψ₀ (p.2 i))-p.1*∫ z, ψ p.1 θ z ∂P)/√p.1-√p.1*(χ₀-χ p.1 θ-∫ z, ψ p.1 θ z ∂P) := by
    rw [Finset.sum_sub_distrib,empirical_sum,empirical_sum]
    field_simp
    rw [sq,hr₂]
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have h₆ : |(∑ i, (ψ p.1 θ (p.2 i)-ψ₀ (p.2 i))-p.1*∫ z, ψ p.1 θ z ∂P)/√p.1| ≤ ε/2 := by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr h₃
  linarith

variable [∀ n, MeasurableSpace (Θ n)]

/-- Theorem 1 of Yiu, Fong, Holmes, and Rousseau under Assumption 1 (a), (b), and (c*), part (i). The measure `G p` is the initial posterior, and `Q p` is the Bayesian bootstrap. The conclusion is weak convergence of the laws in outer probability, which is formula (3) of the source. -/
theorem one_step_bernstein_von_mises {G : ∀ p : Σ n : ℕ, Fin n → Z, Measure (Θ p.1)} [∀ p, IsProbabilityMeasure (G p)]
    {Q : (Σ n : ℕ, Fin n → Z) → Measure (ProbabilityMeasure Z)} [∀ p, IsProbabilityMeasure (Q p)]
    (hQ : ∀ᶠ p in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => P), IsDirichletProcess (∑ i, Measure.dirac (p.2 i)) (Q p))
    (hχ : ∀ n, Measurable (χ n)) (hψ : ∀ n, Measurable (Function.uncurry (ψ n))) (hψ₁ : ∀ n, ∀ θ ∈ H n, MemLp (ψ n θ) 2 P)
    (hψ₀ : Measurable ψ₀) (hψ₂ : MemLp ψ₀ 2 P) (h₀ : ∫ z, ψ₀ z ∂P = 0) (hH : ∀ n, MeasurableSet (H n))
    (hmass : Tendsto (fun p : Σ n : ℕ, Fin n → Z => G p (H p.1)) (outerLimit atTop fun n => Measure.pi fun _ : Fin n => P) (𝓝 1))
    (ha : NoBias P χ χ₀ ψ H) (hb : InfluenceDistance P ψ ψ₀ H) (hc : InfluenceProcess P ψ ψ₀ H) :
    Tendsto (fun p : Σ n : ℕ, Fin n → Z => law ((G p).prod (Q p))
      (((measurable_corrected (hχ p.1) (hψ p.1)).sub_const (χ₀+empirical ψ₀ p.2)).const_mul √p.1))
      (outerLimit atTop fun n => Measure.pi fun _ : Fin n => P) (𝓝 (centered (∫ z, ψ₀ z^2 ∂P).toNNReal)) := by
  have h₁ := mean_tendsto (P := P) hψ₀ (hψ₂.integrable one_le_two)
  have h₂ := mean_tendsto (P := P) (hψ₀.pow_const 2) hψ₂.integrable_sq
  have hv := h₂.sub (h₁.pow 2)
  rw [h₀,zero_pow two_ne_zero,sub_zero] at hv
  exact tendsto_one_step_filter (I := Σ n : ℕ, Fin n → Z) (N := fun p => p.1) (Θ := fun p => Θ p.1)
      (x := fun p => p.2) (χ := fun p => χ p.1) (ψ := fun p => ψ p.1)
    (H := fun p => H p.1) (c := fun p => χ₀+empirical ψ₀ p.2) OuterMaps.tendsto_index hQ (fun p => hχ p.1) (fun p => hψ p.1) hψ₀ (fun p => hH p.1) hmass
    (fun ε hε => eventually_bias_le hψ₁ hψ₂ h₀ ha hc hε)
      (fun ε hε => eventually_empirical_le hψ₁ hψ₂ hb hc hε)
        (fun ε hε => eventually_max_le hψ₀ hψ₂ hε)
    (by rw [Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]; exact hv)

end NonparametricBayes.OneStep
