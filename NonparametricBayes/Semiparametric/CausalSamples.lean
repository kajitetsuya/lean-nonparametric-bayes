/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.BoundedMeans
public import NonparametricBayes.Semiparametric.CausalLaw
public import NonparametricBayes.Semiparametric.CausalMoments
public import NonparametricBayes.Semiparametric.ClassSums
public import NonparametricBayes.Semiparametric.OuterMaps

/-! # The bounds on the samples hold in outer probability
Ray and van der Vaart, Annals of Statistics 48 (2020), conditions (3.4) and (3.5), p. 8, and the proof of Theorem 1, pp. 14–16 of the PDF. The uniform smallness of the empirical process is a statement about the covariates only, so it is stated for a sample of covariates. The outer probability is the same under the law of the full sample. The other uniform bounds follow from it. No Donsker condition or measurable supremum is assumed.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.CausalInference

open BoundedMeans BridgeLimit

variable {Z : Type*} [MeasurableSpace Z] {F : Measure Z} [IsProbabilityMeasure F] {a b : Z → ℝ} {ha : Measurable a} {hb : Measurable b} {A : ℝ}
  {Θ : ℕ → Type*} {η : ∀ n, Θ n → Z → ℝ} {H : ∀ n, Set (Θ n)}

/-- Condition (3.4). The response probabilities in the sets `H n` converge uniformly in mean square. -/
def UniformDistance {Θ : ℕ → Type*} (F : Measure Z) (b : Z → ℝ) (η : ∀ n, Θ n → Z → ℝ) (H : ∀ n, Set (Θ n)) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ n in atTop, ∀ θ ∈ H n, ∫ z, (sigmoid (η n θ z)-b z)^2 ∂F ≤ ε^2

/-- Condition (3.5). The empirical process is uniformly small in outer probability on the sets `H n`. -/
def UniformProcess {Θ : ℕ → Type*} (F : Measure Z) (b : Z → ℝ) (η : ∀ n, Θ n → Z → ℝ) (H : ∀ n, Set (Θ n)) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ p : Σ n : ℕ, Fin n → Z in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => F), ∀ θ ∈ H p.1,
    |∑ i, (sigmoid (η p.1 θ (p.2 i))-b (p.2 i))-p.1*∫ z, (sigmoid (η p.1 θ z)-b z) ∂F| ≤ ε*√p.1

/-- A set of covariate samples has the same outer probability under the law of the covariates and under the law of the full sample. The set need not be measurable. Condition (3.5) is therefore the same for both laws. -/
theorem measure_pi_truthLaw_eq_measure_pi (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (n : ℕ) (S : Set (Fin n → Z)) :
    (Measure.pi fun _ : Fin n => truthLaw F ha hb) ((fun x i => (x i).1) ⁻¹' S) = (Measure.pi fun _ : Fin n => F) S := by
  have hP := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  have hp := measurePreserving_fst_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  have hm := measurePreserving_pi (fun _ : Fin n => truthLaw F ha hb) (fun _ => F) fun _ => hp
  refine le_antisymm (OuterMaps.preimage_le hm S) ?_
  set μ := Measure.pi fun _ : Fin n => truthLaw F ha hb
  let U := toMeasurable μ ((fun x i => (x i).1) ⁻¹' S)
  let V : Set (Fin n → Z) := ⋂ o : Fin n → Response, (fun z i => (z i,o i)) ⁻¹' U
  have hV : MeasurableSet V := MeasurableSet.iInter fun o =>
    (show Measurable fun (z : Fin n → Z) i => (z i,o i) by fun_prop) (measurableSet_toMeasurable _ _)
  have h₁ : S ⊆ V := fun z hz => mem_iInter.mpr fun o => subset_toMeasurable _ _ hz
  have h₂ : (fun (x : Fin n → Z × Response) i => (x i).1) ⁻¹' V ⊆ U := fun x hx => mem_iInter.mp hx fun i => (x i).2
  calc _ ≤ (Measure.pi fun _ : Fin n => F) V := measure_mono h₁
    _ = μ ((fun (x : Fin n → Z × Response) i => (x i).1) ⁻¹' V) := (hm.measure_preimage hV.nullMeasurableSet).symm
    _ ≤ μ U := measure_mono h₂
    _ = _ := measure_toMeasurable _

/-- The sums of squares and the weighted sums of the errors of the response probabilities are uniformly small in outer probability. The weight can depend on an independent variable `e`, and the bounds on its means are uniform in `e`. -/
theorem weighted_eventually {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] {R : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (R n)]
    {ψ : ∀ n, E n → Z × Response → ℝ} (hψ : ∀ n, Measurable (Function.uncurry (ψ n))) {B : ℝ} (hB : 0 < B) (hψ₁ : ∀ n e x, |ψ n e x| ≤ B)
    (hη : ∀ n, ∀ θ ∈ H n, Measurable (η n θ)) (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1) (h₁ : UniformDistance F b η H)
    (h₂ : UniformProcess F b η H)
    (h₃ : ∀ ε, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ e, ∀ θ ∈ H n, √n*|∫ x, ψ n e x*(sigmoid (η n θ x.1)-b x.1) ∂truthLaw F ha hb| ≤ ε)
    (h₄ : ∀ ε, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ e, ∀ θ ∈ H n,
      √n*(abs (∫ z, (sigmoid (η n θ z)-b z) ∂F)*abs (∫ x, ψ n e x ∂truthLaw F ha hb)) ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : Σ n : ℕ, E n × (Fin n → Z × Response) in outerLimit atTop (fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)),
      ∀ θ ∈ H p.1, (∑ i, (sigmoid (η p.1 θ (p.2.2 i).1)-b (p.2.2 i).1)^2 ≤ δ^2*p.1) ∧
        |∑ i, ψ p.1 p.2.1 (p.2.2 i)*(sigmoid (η p.1 θ (p.2.2 i).1)-b (p.2.2 i).1)| ≤ δ*√p.1 := by
  have hP := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  have hp := measurePreserving_fst_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have k₁ : Tendsto (fun κ : ℝ => ENNReal.ofReal (B^2/δ^2*κ^2)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun κ : ℝ => ENNReal.ofReal (B^2/δ^2*κ^2) := ENNReal.continuous_ofReal.comp (by fun_prop)
    have h₄ := h.tendsto 0
    simp only [mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,ENNReal.ofReal_zero] at h₄
    exact h₄.mono_left nhdsWithin_le_nhds
  have hε₂ : 0 < ε/2 := ENNReal.half_pos hε.ne'
  have hs {c : ℝ} (hc : 0 < c) : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ≤ c := eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hc)
  obtain ⟨κ,k₂,k₃,k₄,hκ⟩ := ((k₁.eventually_lt_const hε₂).and ((hs (show 0 < δ/9 by positivity)).and
    ((hs (show 0 < δ/4/(33*B) by positivity)).and self_mem_nhdsWithin))).exists
  replace hκ : 0 < κ := hκ
  have k₅ : 33*B*κ ≤ δ/4 := by
    rw [le_div_iff₀ (by positivity)] at k₄
    linarith
  have k₆ : Tendsto (fun n : ℕ => 53*(Measure.pi fun _ : Fin n => F)
      {z | ¬ ∀ θ ∈ H n, |∑ i, (sigmoid (η n θ (z i))-b (z i))-n*∫ z, (sigmoid (η n θ z)-b z) ∂F| ≤ κ*√n}) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := 53) (h₂ κ hκ) (Or.inr ENNReal.ofNat_ne_top)
    rwa [mul_zero] at h
  have hBκ : 0 < 2*B*κ := by positivity
  filter_upwards [k₆.eventually_le_const hε₂,h₁ (κ/2) (half_pos hκ),h₃ _ hBκ,h₄ _ hBκ,eventually_gt_atTop 0] with n h₇ h₈ h₉ h₁₀ hn
  let f : H n → Z → ℝ := fun θ z => sigmoid (η n θ z)-b z
  have hf (θ : H n) : Measurable (f θ) := (continuous_sigmoid.measurable.comp (hη n θ θ.2)).sub hb
  have hf₁ (θ : H n) (z : Z) : |f θ z| ≤ 1 :=
    abs_le.mpr ⟨by linarith [sigmoid_nonneg (η n θ z),(hb₁ z).2],by linarith [sigmoid_le_one (η n θ z),(hb₁ z).1]⟩
  have hi (θ : H n) : ∫ x, f θ x.1 ∂truthLaw F ha hb = ∫ z, f θ z ∂F := integral_covariate ha₁ hb₁ (hf θ)
  obtain ⟨N,hN,hN₁,hN₂⟩ :=
      Thinning.exists_class_sums (P := truthLaw F ha hb) (f := fun θ x => f θ x.1) (hψ n) hB (hψ₁ n)
        hn hκ k₃ k₅
    (fun θ => MemLp.of_bound ((hf θ).comp measurable_fst).aestronglyMeasurable 1 (ae_of_all _ fun x => hf₁ θ x.1)) fun θ => (integral_covariate ha₁ hb₁ ((hf θ).pow_const 2)).trans_le (h₈ θ θ.2)
  have h₁₁ (e : E n) : (Measure.pi fun _ : Fin n => truthLaw F ha hb) {x | (e,x) ∈ N} ≤ ε := by
    refine (hN₁ e).trans ((add_le_add ((mul_le_mul_right ?_ 53).trans h₇) k₂.le).trans_eq (ENNReal.add_halves ε))
    refine le_trans (measure_mono fun x hx => ?_) (OuterMaps.preimage_le (measurePreserving_pi (fun _ : Fin n => truthLaw F ha hb) _ fun _ => hp) _)
    intro h
    refine hx fun θ => ?_
    rw [hi θ]
    exact h θ θ.2
  refine (measure_mono (t := N) fun w hw => ?_).trans ?_
  · by_contra hx
    refine hw fun θ hθ => ?_
    obtain ⟨j₁,j₂⟩ := hN₂ w.1 w.2 hx ⟨θ,hθ⟩
    refine ⟨j₁,j₂ (h₉ w.1 θ hθ) ?_⟩
    rw [hi ⟨θ,hθ⟩]
    exact h₁₀ w.1 θ hθ
  · rw [Measure.prod_apply hN]
    exact (lintegral_mono h₁₁).trans_eq (by simp)

/-- All retained functions satisfy the bounds in outer probability. -/
theorem retained_eventually (hη : ∀ n, ∀ θ ∈ H n, Measurable (η n θ)) (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1)
    (h₁ : UniformDistance F b η H) (h₂ : UniformProcess F b η H) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : Σ n : ℕ, Fin n → Z × Response in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => truthLaw F ha hb),
      ∀ θ ∈ H p.1, Retained F a b δ p.2 (η p.1 θ) := by
  have hP := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  have hA : 0 < A := by
    obtain ⟨z⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure F
    linarith [(ha₁ z).1,(ha₁ z).2]
  have hξ : ∫ x, multiplierError a x ∂truthLaw F ha hb = 0 := by
    have h :=
        integral_truthLaw_eq_zero (F := F) (ha := ha) (hb := hb) ha₁ hb₁ (f := fun _ => 1)
          measurable_const fun _ => by simp
    simpa only [mul_one] using h
  have h₃ := weighted_eventually (E := fun _ => Unit) (R := fun _ => Measure.dirac ()) (ψ := fun _ _ => multiplierError a) (a := a) (ha := ha) (hb := hb)
    (fun _ => (measurable_multiplierError ha).comp measurable_snd) hA
      (fun _ _ => abs_multiplierError_le ha₁) hη ha₁ hb₁ h₁ h₂
    (fun ε hε => .of_forall fun n e θ hθ => by
      have h :=
          integral_truthLaw_eq_zero (F := F) (ha := ha) (hb := hb) ha₁ hb₁
            (f := fun z => sigmoid (η n θ z)-b z)
        ((continuous_sigmoid.measurable.comp (hη n θ hθ)).sub hb) fun z =>
        abs_le.mpr ⟨by linarith [sigmoid_nonneg (η n θ z),(hb₁ z).2],by linarith [sigmoid_le_one (η n θ z),(hb₁ z).1]⟩
      rw [h,abs_zero,mul_zero]
      exact hε.le) (fun ε hε => .of_forall fun n e θ hθ => by
      rw [hξ,abs_zero,mul_zero,mul_zero]
      exact hε.le) hδ
  have h₄ := (OuterMaps.tendsto_map (L := atTop) (P := fun n : ℕ => Measure.pi fun _ : Fin n => truthLaw F ha hb)
    (Q := fun n : ℕ => (Measure.dirac ()).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)) (f := fun n x => ((),x)) fun n =>
      ⟨measurable_prodMk_left,(Measure.dirac_prod ()).symm⟩).eventually h₃
  filter_upwards [h₄,OuterMaps.tendsto_index.eventually (h₁ δ hδ)] with p h₅ h₆ θ hθ
  exact ⟨(h₅ θ hθ).2,(h₅ θ hθ).1,h₆ θ hθ⟩

/-- The averages at the truth satisfy the bounds in outer probability. -/
theorem eventually_centeredSample_centered (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1)
    {c : (Σ n : ℕ, Fin n → Z × Response) → ℝ}
    (hc : Tendsto (fun p : Σ n : ℕ, Fin n → Z × Response => √p.1*((p.1:ℝ)⁻¹*∑ i, influenceTerm a b (p.2 i)-c p))
      (outerLimit atTop fun n => Measure.pi fun _ : Fin n => truthLaw F ha hb) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : Σ n : ℕ, Fin n → Z × Response in outerLimit atTop (fun n => Measure.pi fun _ : Fin n => truthLaw F ha hb),
      CenteredSample F a b δ (∫ z, a z*(b z*(1-b z)) ∂F) (c p) p.2 := by
  have hP := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  have h₁ :=
      eventually_mean_le (P := truthLaw F ha hb)
        (f := fun x => observed x.2*a x.1^2*(b x.1*(1-b x.1))) (B := A^2)
    (((measurable_response observed).mul ((ha.comp measurable_fst).pow_const 2)).mul
        ((hb.comp measurable_fst).mul ((hb.comp measurable_fst).const_sub 1)))
          (abs_observed_le_sq ha₁ hb₁) hδ
  rw [integral_truthLaw_eq ha₁ hb₁] at h₁
  have h₂ :=
      eventually_mean_le (P := truthLaw F ha hb) (f := fun x => b x.1) (B := 1)
        (hb.comp measurable_fst)
    (fun x => abs_le.mpr ⟨by linarith [(hb₁ x.1).1],(hb₁ x.1).2⟩) hδ
  have h₃ :=
      eventually_mean_le (P := truthLaw F ha hb) (f := fun x => b x.1^2) (B := 1)
        ((hb.pow_const 2).comp measurable_fst)
    (fun x => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [(hb₁ x.1).1],(hb₁ x.1).2⟩)) hδ
  rw [integral_covariate ha₁ hb₁ hb] at h₂
  rw [integral_covariate ha₁ hb₁ (hb.pow_const 2)] at h₃
  have h₄ := (tendsto_zero_iff_abs_tendsto_zero _).mp hc
  filter_upwards [h₁,h₂,h₃,h₄.eventually_le_const hδ] with p k₁ k₂ k₃ k₄
  exact ⟨k₁,k₄,k₂,k₃⟩

end NonparametricBayes.CausalInference
