/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CausalSamples
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Replacing the least favorable direction by an estimate
Ray and van der Vaart, Annals of Statistics 48 (2020), proof of Theorem 2, pp. 16–17 of the PDF. The source uses Lemma 3 of its supplement to compare the log-likelihoods after shifts in the true and in the estimated direction. Here the comparison is a deterministic bound and three events of large probability. The estimate is independent of the sample. The product of the two rates of convergence has to be of smaller order than the inverse square root of the sample size.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.CausalInference

open BoundedMeans

variable {Z : Type*} {n : ℕ}

/-- The residual of an observed response. -/
def residual (b : Z → ℝ) (x : Z × Response) : ℝ := success x.2-observed x.2*b x.1

/-- The difference of the log-likelihoods after shifts in two directions is small if three sums over the sample are small. -/
theorem abs_responseLog_le (hn : 0 < n) {η a d b : Z → ℝ} {B δ : ℝ} (ha : ∀ z, |a z| ≤ B)
    (hd : ∀ z, |d z| ≤ B) (x : Fin n → Z × Response)
    (h₁ : |∑ i, (a (x i).1-d (x i).1)*residual b (x i)| ≤ δ*√n)
    (h₂ : |∑ i, observed (x i).2*(a (x i).1-d (x i).1)*(sigmoid (η (x i).1)-b (x i).1)| ≤ δ*√n)
    (h₃ : ∑ i, |a (x i).1-d (x i).1| ≤ δ*n) (t : ℝ) :
    |responseLog (shiftedLogit a n t η) x-responseLog (shiftedLogit d n t η) x| ≤ 2*abs t*δ+t^2*B*δ+2*abs t^3*B^3/√n := by
  have hn₀ : (0:ℝ) < n := by positivity
  have hr : 0 < √(n:ℝ) := sqrt_pos.mpr hn₀
  have hr₂ : √(n:ℝ)*√n = n := mul_self_sqrt hn₀.le
  set s := t/√n with hs
  have hs₁ : abs s*√n = |t| := by rw [hs,abs_div,abs_of_pos hr,div_mul_cancel₀ _ hr.ne']
  have hs₂ : s^2*n = t^2 := by rw [hs,div_pow,sq_sqrt hn₀.le,div_mul_cancel₀ _ hn₀.ne']
  let D := fun i => a (x i).1-d (x i).1
  let p := fun i => sigmoid (η (x i).1)
  let o := fun i => observed (x i).2
  let R : (Z → ℝ) → Fin n → ℝ := fun c i => responseScore (x i).2 (η (x i).1)-responseScore (x i).2 (η (x i).1-s*c (x i).1)-
    s*c (x i).1*(success (x i).2-o i*p i)-(s*c (x i).1)^2/2*(o i*(p i*(1-p i)))
  have hR {c : Z → ℝ} (hc : ∀ z, |c z| ≤ B) : |∑ i, R c i| ≤ |t|^3*B^3/√n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => (abs_responseScore_le_abs_pow _ _ _).trans
      (show |s*c (x i).1|^3 ≤ (abs s*B)^3 from ?_)).trans_eq ?_)
    · rw [abs_mul]
      have h := hc (x i).1
      gcongr
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hs,abs_div,abs_of_pos hr]
      calc _ = √(n:ℝ)*√n*(|t|/√n*B)^3 := by rw [hr₂]
        _ = _ := by field_simp
  let U := ∑ i, (a (x i).1^2-d (x i).1^2)*(o i*(p i*(1-p i)))
  have hU : |U| ≤ 2*B*(δ*n) := by
    have hB : 0 ≤ B := (abs_nonneg _).trans (ha (x ⟨0,hn⟩).1)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (?_ : _ ≤ 2*B*|D i|)).trans
      ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))))
    have k₁ : a (x i).1^2-d (x i).1^2 = (a (x i).1+d (x i).1)*D i := by
      change _ = _*(a (x i).1-d (x i).1)
      ring
    have k₂ := observed_mem (x i).2
    have k₃ : 0 ≤ p i ∧ p i ≤ 1 := ⟨sigmoid_nonneg _,sigmoid_le_one _⟩
    have k₄ : 0 ≤ p i*(1-p i) := mul_nonneg k₃.1 (by linarith)
    have k₅ : |o i*(p i*(1-p i))| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg k₂.1 k₄)]
      exact mul_le_one_of_nonneg k₂ k₄ k₃
    have k₆ : |a (x i).1+d (x i).1| ≤ 2*B := (abs_add_le _ _).trans (by linarith [ha (x i).1,hd (x i).1])
    rw [abs_mul,k₁,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) k₅).trans (mul_le_mul_of_nonneg_right k₆ (abs_nonneg _))
  have e : responseLog (shiftedLogit a n t η) x-responseLog (shiftedLogit d n t η) x =
      (∑ i, R d i-∑ i, R a i)+(-(s*∑ i, D i*residual b (x i))+s*∑ i, o i*D i*(p i-b (x i).1))+-(s^2/2*U) := by
    simp only [responseLog,shiftedLogit,U,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [R,D,residual,o]
    ring
  have l₁ : |s*∑ i, D i*residual b (x i)| ≤ abs t*δ := by
    rw [abs_mul,← hs₁]
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg s)).trans_eq (by ring)
  have l₂ : |s*∑ i, o i*D i*(p i-b (x i).1)| ≤ abs t*δ := by
    rw [abs_mul,← hs₁]
    exact (mul_le_mul_of_nonneg_left h₂ (abs_nonneg s)).trans_eq (by ring)
  have l₃ : |s^2/2*U| ≤ t^2*B*δ := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^2/2),← hs₂]
    exact (mul_le_mul_of_nonneg_left hU (by positivity)).trans_eq (by ring)
  have l₄ := hR hd
  have l₅ := hR ha
  have l₆ : 2*abs t^3*B^3/√n = |t|^3*B^3/√n+|t|^3*B^3/√n := by ring
  rw [e,l₆]
  rw [abs_le] at l₁ l₂ l₃ l₄ l₅ ⊢
  constructor <;> linarith [l₁.1,l₁.2,l₂.1,l₂.2,l₃.1,l₃.2,l₄.1,l₄.2,l₅.1,l₅.2]

variable [MeasurableSpace Z]

/-- The Cauchy–Schwarz inequality for bounded functions with bounds on their norms. -/
theorem product_le {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {u v : X → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    {B C τ ε : ℝ} (hu₁ : ∀ x, |u x| ≤ B) (hv₁ : ∀ x, |v x| ≤ C) (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (h₁ : ∫ x, u x^2 ∂P ≤ τ^2) (h₂ : ∫ x, v x^2 ∂P ≤ ε^2) :
    ∫ x, abs (u x)*|v x| ∂P ≤ τ*ε := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (f := fun x => |u x|) (g := fun x => |v x|) HolderConjugate.two_two
    (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ fun x => abs_nonneg _)
    (MemLp.of_bound (continuous_abs.measurable.comp hu).aestronglyMeasurable B (ae_of_all _ fun x => by rw [norm_eq_abs,abs_abs]; exact hu₁ x))
    (MemLp.of_bound (continuous_abs.measurable.comp hv).aestronglyMeasurable C (ae_of_all _ fun x => by rw [norm_eq_abs,abs_abs]; exact hv₁ x))
  simp only [rpow_two,sq_abs,← sqrt_eq_rpow] at h
  exact h.trans (mul_le_mul ((sqrt_le_sqrt h₁).trans_eq (sqrt_sq hτ)) ((sqrt_le_sqrt h₂).trans_eq (sqrt_sq hε)) (sqrt_nonneg _) hτ)

variable {F : Measure Z} [IsProbabilityMeasure F] {a b : Z → ℝ} {ha : Measurable a} {hb : Measurable b} {A B : ℝ}
  {Θ : ℕ → Type*} {η : ∀ n, Θ n → Z → ℝ} {H : ∀ n, Set (Θ n)}

/-- The residual has conditional mean zero, and its conditional variance is at most one. -/
theorem residual_moments (ha₁ : ∀ z, a z ∈ Icc 1 A) (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1) {f : Z → ℝ} (hf : Measurable f) {C : ℝ} (hf₁ : ∀ z, |f z| ≤ C) :
    MemLp (fun x => f x.1*residual b x) 2 (truthLaw F ha hb) ∧ ∫ x, f x.1*residual b x ∂truthLaw F ha hb = 0 ∧
      variance (fun x => f x.1*residual b x) (truthLaw F ha hb) ≤ ∫ z, f z^2 ∂F := by
  have hP := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  have hm : Measurable fun x : Z × Response => f x.1*residual b x :=
    (hf.comp measurable_fst).mul ((measurable_response success).sub ((measurable_response observed).mul (hb.comp measurable_fst)))
  have hr (x : Z × Response) : |residual b x| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := hb₁ x.1
    unfold residual
    match x.2 with
    | .missing => simp [success,observed]
    | .recorded true => simp only [success,observed,ite_true]; exact abs_le.mpr ⟨by linarith,by linarith⟩
    | .recorded false => simp only [success,observed,Bool.false_eq_true,ite_false]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hB (x : Z × Response) : |f x.1*residual b x| ≤ |f x.1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hr x)
  have h₁ : MemLp (fun x => f x.1*residual b x) 2 (truthLaw F ha hb) :=
    MemLp.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun x => (hB x).trans (hf₁ x.1))
  refine ⟨h₁,?_,(variance_le_expectation_sq hm.aestronglyMeasurable).trans ?_⟩
  · rw [integral_causalLaw (inv_mem ha₁) hb₁ (h₁.integrable one_le_two)]
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (integral_zero _ _)
    simp only [responseMass,residual,success,observed,ite_true,Bool.false_eq_true,ite_false]
    ring
  · rw [← integral_covariate (ha := ha) (hb := hb) ha₁ hb₁ (hf.pow_const 2)]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ?_ (ae_of_all _ fun x => ?_)
    · refine Integrable.of_bound ((hf.pow_const 2).comp measurable_fst).aestronglyMeasurable (C^2) (ae_of_all _ fun x => ?_)
      rw [norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf₁ x.1) 2
    · exact sq_le_sq.mpr (hB x)

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] {R : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (R n)] {d : ∀ n, E n → Z → ℝ}
  {τ : ℕ → ℝ}

/-- The two sums that do not involve the prior are small in outer probability. -/
theorem direction_sums (hd : ∀ n, Measurable (Function.uncurry (d n))) (hd₁ : ∀ n e z, |d n e z| ≤ B) (ha₁ : ∀ z, a z ∈ Icc 1 A) (hAB : A ≤ B)
    (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1) (hτ : Tendsto τ atTop (𝓝 0)) (hdτ : ∀ n e, ∫ z, (a z-d n e z)^2 ∂F ≤ τ n^2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : Σ n : ℕ, E n × (Fin n → Z × Response) in outerLimit atTop (fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)),
      |∑ i, (a (p.2.2 i).1-d p.1 p.2.1 (p.2.2 i).1)*residual b (p.2.2 i)| ≤ δ*√p.1 ∧
        ∑ i, |a (p.2.2 i).1-d p.1 p.2.1 (p.2.2 i).1| ≤ δ*p.1 := by
  have hP := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  have ha₂ (z : Z) : |a z| ≤ B := abs_le.mpr ⟨by linarith [(ha₁ z).1,(ha₁ z).2],(ha₁ z).2.trans hAB⟩
  have hD (n : ℕ) (e : E n) (z : Z) : |a z-d n e z| ≤ 2*B := (abs_sub _ _).trans (by linarith [ha₂ z,hd₁ n e z])
  have hD₁ (n : ℕ) : Measurable fun w : E n × Z => a w.2-d n w.1 w.2 := (ha.comp measurable_snd).sub (hd n)
  have hD₂ (n : ℕ) (e : E n) : Measurable fun z => a z-d n e z := (hD₁ n).comp measurable_prodMk_left
  have hc (n : ℕ) (i : Fin n) : Measurable fun w : E n × (Fin n → Z × Response) => a (w.2 i).1-d n w.1 (w.2 i).1 :=
    (hD₁ n).comp (by fun_prop : Measurable fun w : E n × (Fin n → Z × Response) => (w.1,(w.2 i).1))
  have hres : Measurable (residual b) := (measurable_response success).sub ((measurable_response observed).mul (hb.comp measurable_fst))
  have h₁ : Tendsto (fun n => ENNReal.ofReal (τ n^2/δ^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((hτ.pow 2).div_const (δ^2))
  have k₁ :=
      OuterMaps.eventually_notMem_of_sections (L := atTop) (R := R)
        (P := fun n : ℕ => Measure.pi fun _ : Fin n => truthLaw F ha hb)
    (N := fun n => {w | δ*√n ≤ |∑ i, (a (w.2 i).1-d n w.1 (w.2 i).1)*residual b (w.2 i)|})
    (fun n => measurableSet_le measurable_const (continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun i _ => (hc n i).mul
      (hres.comp (by fun_prop : Measurable fun w : E n × (Fin n → Z × Response) => w.2 i))))) h₁ (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine ae_of_all _ fun e => ?_
      have hn₀ : (0:ℝ) < n := by positivity
      obtain ⟨m₁,m₂,m₃⟩ := residual_moments (F := F) (ha := ha) (hb := hb) ha₁ hb₁ (hD₂ n e) (hD n e)
      have h :=
          coordinate_tail_le (n := n) (Y := fun _ x => (a x.1-d n e x.1)*residual b x)
            (v := n*τ n^2) (fun _ => m₁) (by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (m₃.trans (hdτ n e)) hn₀.le) (show 0 < δ*√n by positivity)
      simp only [m₂,Finset.sum_const_zero,sub_zero] at h
      refine h.trans_eq (congrArg _ ?_)
      rw [mul_pow,sq_sqrt hn₀.le]
      field_simp)
  have hI (n : ℕ) : Measurable fun e => ∫ z, (a z-d n e z)^2 ∂F := ((hD₁ n).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  have h₂ : Tendsto (fun n : ℕ => ENNReal.ofReal ((2*B)^4/(δ^2/2)^2/n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat ((2*B)^4/(δ^2/2)^2))
  have k₂ :=
      OuterMaps.eventually_notMem_of_sections (L := atTop) (R := R)
        (P := fun n : ℕ => Measure.pi fun _ : Fin n => truthLaw F ha hb)
    (N := fun n => {w | n*(δ^2/2) ≤ |∑ i, (a (w.2 i).1-d n w.1 (w.2 i).1)^2-n*∫ z, (a z-d n w.1 z)^2 ∂F|})
    (fun n => measurableSet_le measurable_const (continuous_abs.measurable.comp ((Finset.measurable_fun_sum _ fun i _ => (hc n i).pow_const 2).sub
      (((hI n).comp measurable_fst).const_mul _)))) h₂ (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      refine ae_of_all _ fun e => ?_
      have hn₀ : (0:ℝ) < n := by positivity
      have h :=
          sum_tail_le (P := truthLaw F ha hb) (f := fun x => (a x.1-d n e x.1)^2) (B := (2*B)^2)
            (((hD₂ n e).pow_const 2).comp measurable_fst)
        (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD n e x.1) 2) n (show 0 < n*(δ^2/2) by positivity)
      rw [integral_covariate ha₁ hb₁ ((hD₂ n e).pow_const 2)] at h
      refine h.trans_eq (congrArg _ ?_)
      field_simp)
  have h₃ : ∀ᶠ n in atTop, τ n^2 ≤ δ^2/2 := by
    have h := hτ.pow 2
    rw [zero_pow two_ne_zero] at h
    exact h.eventually_le_const (by positivity)
  filter_upwards [k₁,k₂,OuterMaps.tendsto_index.eventually h₃] with p l₁ l₂ l₃
  refine ⟨(not_le.mp l₁).le,mean_abs_le hδ.le ?_⟩
  have l₄ := (abs_lt.mp (not_le.mp l₂)).2
  have l₅ := mul_le_mul_of_nonneg_left ((hdτ p.1 p.2.1).trans l₃) (Nat.cast_nonneg (α := ℝ) p.1)
  linarith

/-- Shifts in the true and in the estimated direction have equivalent likelihoods, uniformly over the retained parameters. -/
theorem eventually_abs_responseLog_le (hd : ∀ n, Measurable (Function.uncurry (d n)))
    (hd₁ : ∀ n e z, |d n e z| ≤ B) (ha₁ : ∀ z, a z ∈ Icc 1 A) (hAB : A ≤ B)
    (hb₁ : ∀ z, b z ∈ Icc (0:ℝ) 1) (hτ : Tendsto τ atTop (𝓝 0)) (hτ₀ : ∀ n, 0 ≤ τ n) (hdτ : ∀ n e, ∫ z, (a z-d n e z)^2 ∂F ≤ τ n^2)
    (hη : ∀ n, ∀ θ ∈ H n, Measurable (η n θ)) {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr : Tendsto r atTop (𝓝 0))
    (h₁ : ∀ n, ∀ θ ∈ H n, ∫ z, (sigmoid (η n θ z)-b z)^2 ∂F ≤ r n^2) (h₂ : UniformProcess F b η H)
    (hτr : Tendsto (fun n : ℕ => √n*(τ n*r n)) atTop (𝓝 0)) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Σ n : ℕ, E n × (Fin n → Z × Response) in outerLimit atTop (fun n => (R n).prod (Measure.pi fun _ : Fin n => truthLaw F ha hb)),
      ∀ θ ∈ H p.1, |responseLog (shiftedLogit a p.1 t (η p.1 θ)) p.2.2-responseLog (shiftedLogit (d p.1 p.2.1) p.1 t (η p.1 θ)) p.2.2| ≤ ε := by
  have hP := isProbabilityMeasure_causalLaw (F := F) (he := ha.inv) (hc := hb) (inv_mem ha₁) hb₁
  have hB : 1 ≤ B := by
    obtain ⟨z⟩ : Nonempty Z := nonempty_of_isProbabilityMeasure F
    linarith [(ha₁ z).1,(ha₁ z).2]
  have ha₂ (z : Z) : |a z| ≤ B := abs_le.mpr ⟨by linarith [(ha₁ z).1,(ha₁ z).2],(ha₁ z).2.trans hAB⟩
  have hD (n : ℕ) (e : E n) (z : Z) : |a z-d n e z| ≤ 2*B := (abs_sub _ _).trans (by linarith [ha₂ z,hd₁ n e z])
  have hD₁ (n : ℕ) : Measurable fun w : E n × Z => a w.2-d n w.1 w.2 := (ha.comp measurable_snd).sub (hd n)
  have hD₂ (n : ℕ) (e : E n) : Measurable fun z => a z-d n e z := (hD₁ n).comp measurable_prodMk_left
  let ψ : ∀ n, E n → Z × Response → ℝ := fun n e x => observed x.2*(a x.1-d n e x.1)
  have hψ (n : ℕ) : Measurable (Function.uncurry (ψ n)) := ((measurable_response observed).comp measurable_snd).mul
    ((hD₁ n).comp (by fun_prop : Measurable fun w : E n × Z × Response => (w.1,w.2.1)))
  have hψ₁ (n : ℕ) (e : E n) (x : Z × Response) : |ψ n e x| ≤ |a x.1-d n e x.1| := by
    have h := observed_mem x.2
    rw [abs_mul,abs_of_nonneg h.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h.2
  have hdist : UniformDistance F b η H := fun ε hε => by
    filter_upwards [hr.eventually_le_const hε] with n hn θ hθ
    exact (h₁ n θ hθ).trans (pow_le_pow_left₀ (hr₀ n) hn 2)
  have hf (n : ℕ) (θ : Θ n) (hθ : θ ∈ H n) : Measurable fun z => sigmoid (η n θ z)-b z := (continuous_sigmoid.measurable.comp (hη n θ hθ)).sub hb
  have hf₁ (n : ℕ) (θ : Θ n) (z : Z) : |sigmoid (η n θ z)-b z| ≤ 1 :=
    abs_le.mpr ⟨by linarith [sigmoid_nonneg (η n θ z),(hb₁ z).2],by linarith [sigmoid_le_one (η n θ z),(hb₁ z).1]⟩
  have hψ₂ (n : ℕ) (e : E n) {f : Z → ℝ} (hf : Measurable f) (hf₁ : ∀ z, |f z| ≤ 1) {s : ℝ} (hs : 0 ≤ s) (hs₁ : ∫ z, f z^2 ∂F ≤ s^2) :
      |∫ x, ψ n e x*f x.1 ∂truthLaw F ha hb| ≤ τ n*s := by
    have hi : Integrable (fun x : Z × Response => abs (a x.1-d n e x.1)*|f x.1|) (truthLaw F ha hb) := by
      refine Integrable.of_bound ((continuous_abs.measurable.comp ((hD₂ n e).comp measurable_fst)).mul
        (continuous_abs.measurable.comp (hf.comp measurable_fst))).aestronglyMeasurable (2*B) (ae_of_all _ fun x => ?_)
      rw [norm_eq_abs,abs_mul,abs_abs,abs_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf₁ x.1)).trans (hD n e x.1)
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) hi (ae_of_all _ fun x => ?_)).trans ?_)
    · change |ψ n e x*f x.1| ≤ abs (a x.1-d n e x.1)*|f x.1|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hψ₁ n e x) (abs_nonneg _)
    · rw [integral_covariate ha₁ hb₁ (f := fun z => abs (a z-d n e z)*|f z|)
        ((continuous_abs.measurable.comp (hD₂ n e)).mul (continuous_abs.measurable.comp hf))]
      exact product_le (hD₂ n e) hf (hD n e) hf₁ (hτ₀ n) hs (hdτ n e) hs₁
  have hψ₃ (n : ℕ) (e : E n) : |∫ x, ψ n e x ∂truthLaw F ha hb| ≤ τ n := by
    have h := hψ₂ n e (f := fun _ => 1) measurable_const (fun _ => by simp) zero_le_one (by simp)
    simpa only [mul_one] using h
  have hf₂ (n : ℕ) (θ : Θ n) (hθ : θ ∈ H n) : |∫ z, (sigmoid (η n θ z)-b z) ∂F| ≤ r n := by
    have h :=
        product_le (P := F) (u := fun _ => 1) measurable_const (hf n θ hθ) (B := 1)
          (fun _ => by simp) (hf₁ n θ) zero_le_one (hr₀ n)
      (by simp) (h₁ n θ hθ)
    simp only [abs_one,one_mul] at h
    exact abs_integral_le_integral_abs.trans h
  let e₁ : ℝ → ℕ → ℝ := fun δ n => 2*abs t*δ+t^2*B*δ+2*abs t^3*B^3/√n
  obtain ⟨δ,hδ₁,hδ⟩ : ∃ δ : ℝ, 2*abs t*δ+t^2*B*δ ≤ ε/2 ∧ 0 < δ := by
    refine ⟨ε/2/(2*abs t+t^2*B+1),?_,by positivity⟩
    rw [← add_mul,mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith
  have h₅ : ∀ᶠ n : ℕ in atTop, 2*abs t^3*B^3/√n ≤ ε/2 :=
    (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually_le_const (half_pos hε)
  have h₃ := weighted_eventually (R := R) (a := a) (ha := ha) (hb := hb) hψ (show 0 < 2*B by linarith) (fun n e x => (hψ₁ n e x).trans (hD n e x.1))
    hη ha₁ hb₁ hdist h₂
    (fun ε hε => by
      filter_upwards [hτr.eventually_le_const hε] with n hn e θ hθ
      exact (mul_le_mul_of_nonneg_left (hψ₂ n e (hf n θ hθ) (hf₁ n θ) (hr₀ n) (h₁ n θ hθ)) (sqrt_nonneg _)).trans hn)
    (fun ε hε => by
      filter_upwards [hτr.eventually_le_const hε] with n hn e θ hθ
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (hf₂ n θ hθ) (hψ₃ n e) (abs_nonneg _) (hr₀ n)) (sqrt_nonneg _)).trans ?_
      rwa [mul_comm (r n)]) hδ
  filter_upwards [h₃,direction_sums (R := R) hd hd₁ ha₁ hAB hb₁ hτ hdτ hδ,OuterMaps.tendsto_index.eventually (h₅.and (eventually_gt_atTop 0))]
    with p l₁ l₂ l₃ θ hθ
  exact (abs_responseLog_le l₃.2 ha₂ (hd₁ p.1 p.2.1) p.2.2 l₂.1 (l₁ θ hθ).2 l₂.2 t).trans
      (by linarith [l₃.1])

end NonparametricBayes.CausalInference
