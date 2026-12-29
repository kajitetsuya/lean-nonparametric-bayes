/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.DirichletAverages

/-! # Gaussian limits of averages with Dirichlet weights
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. The Lindeberg condition for the scaled sums, the limits of their covariances, and the convergence of all finite-dimensional marginals.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.DirichletAverages
open GammaMoments EmpiricalProcess.CubeRoot

variable {T Θ : Type*} [MeasurableSpace Θ] {m : ℕ → ℕ} {a : ∀ n, Fin (m n) → ℝ≥0} {ρ : ∀ n, Fin (m n) → Measure Θ} {φ : Θ → T → ℝ} {H : Θ → ℝ} {B : ℝ} {V : T → T → ℝ} {μ : T → ℝ}

/-- One term of the scaled sum. -/
def term (a : ∀ n, Fin (m n) → ℝ≥0) (ρ : ∀ n, Fin (m n) → Measure Θ) (φ : Θ → T → ℝ) (n : ℕ) (z : ℝ × Θ) (t : T) : ℝ := (√(n : ℝ))⁻¹*(z.1*(φ z.2 t-center a ρ φ n t))

/-- An envelope of the terms. -/
def termEnvelope (a : ∀ n, Fin (m n) → ℝ≥0) (ρ : ∀ n, Fin (m n) → Measure Θ) (H : Θ → ℝ) (n : ℕ) (z : ℝ × Θ) : ℝ := (√(n : ℝ))⁻¹*(abs z.1*(H z.2+centerBound a ρ H n))

variable [∀ n i, IsProbabilityMeasure (ρ n i)]

theorem Conditions.term_le (h : Conditions a ρ φ H B V μ) (n : ℕ) (z : ℝ × Θ) (t : T) : abs (term a ρ φ n z t) ≤ termEnvelope a ρ H n z := by
  unfold term termEnvelope
  rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  gcongr
  exact (abs_sub _ _).trans (add_le_add (h.envelope _ _) (h.center_le n t))

theorem Conditions.bddAbove_range_norm_scaledSum (h : Conditions a ρ φ H B V μ) (n : ℕ)
    (x : Fin (m n) → ℝ × Θ) : BddAbove (range fun t => ‖scaledSum a ρ φ n x t‖) := by
  refine ⟨∑ i, termEnvelope a ρ H n (x i),?_⟩
  rintro _ ⟨t,rfl⟩
  change ‖(√(n : ℝ))⁻¹*∑ i, (x i).1*(φ (x i).2 t-center a ρ φ n t)‖ ≤ _
  rw [Real.norm_eq_abs,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h.term_le n (x i) t)


theorem Conditions.shifted_memLp (h : Conditions a ρ φ H B V μ) (n : ℕ) (i : Fin (m n)) : MemLp (fun θ => H θ+centerBound a ρ H n) 2 (ρ n i) := (h.square n i).add (memLp_const _)

theorem Conditions.envelope_memLp (h : Conditions a ρ φ H B V μ) (n : ℕ) (i : Fin (m n)) : MemLp (termEnvelope a ρ H n) 2 ((gammaCell (a n i)).prod (ρ n i)) := by
  have h₁ := (cell_memLp (a n i) (h.shifted_memLp n i)).norm.const_mul (√(n : ℝ))⁻¹
  refine h₁.congr_norm ?_ (Eventually.of_forall fun z => ?_)
  · have hm : Measurable fun z : ℝ × Θ => abs z.1 := measurable_fst.norm
    exact ((hm.mul ((h.envelope_measurable.comp measurable_snd).add_const _)).const_mul _).aestronglyMeasurable
  · unfold termEnvelope
    simp only [norm_mul,Real.norm_eq_abs,abs_abs]

theorem Conditions.term_mean_eq (h : Conditions a ρ φ H B V μ) (n : ℕ) (i : Fin (m n)) (t : T) :
    ∫ z, term a ρ φ n z t ∂(gammaCell (a n i)).prod (ρ n i) = (√(n : ℝ))⁻¹*((a n i : ℝ)*((∫ θ, φ θ t ∂ρ n i)-center a ρ φ n t)) := by
  unfold term
  rw [integral_const_mul,
      integral_prod_gammaCell_eq_integral (a n i) fun θ => φ θ t-center a ρ φ n t,integral_sub
        ((h.memLp n i t).integrable one_le_two) (integrable_const _)]
  simp

omit [∀ n i, IsProbabilityMeasure (ρ n i)] in
theorem center_sum (a : ∀ n, Fin (m n) → ℝ≥0) (ρ : ∀ n, Fin (m n) → Measure Θ) (φ : Θ → T → ℝ) (n : ℕ) (t : T) : ∑ i, (a n i : ℝ)*((∫ θ, φ θ t ∂ρ n i)-center a ρ φ n t) = 0 := by
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul]
  unfold center
  by_cases h₀ : ∑ i, (a n i : ℝ) = 0
  · have h₁ (i : Fin (m n)) : (a n i : ℝ) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (a n i).coe_nonneg).mp h₀ i (Finset.mem_univ i)
    simp [h₁]
  · rw [mul_div_cancel₀ _ h₀,sub_self]

theorem Conditions.toLInf_scaledSum_eq_sum (h : Conditions a ρ φ H B V μ) (n : ℕ)
    (x : Fin (m n) → ℝ × Θ) (t : T) :
    toLInf (scaledSum a ρ φ n x) t = ∑ i, (term a ρ φ n (x i) t-∫ z, term a ρ φ n z t ∂(gammaCell (a n i)).prod (ρ n i)) := by
  rw [toLInf_apply (h.bddAbove_range_norm_scaledSum n x),Finset.sum_sub_distrib]
  simp only [h.term_mean_eq]
  rw [← Finset.mul_sum,center_sum,mul_zero,sub_zero]
  exact Finset.mul_sum _ _ _

theorem Conditions.term_covariance_eq (h : Conditions a ρ φ H B V μ) {n : ℕ} (i : Fin (m n))
    (s t : T) :
    ∫ z, (term a ρ φ n z s-∫ z', term a ρ φ n z' s ∂(gammaCell (a n i)).prod (ρ n i))*(term a ρ φ n z t-∫ z', term a ρ φ n z' t ∂(gammaCell (a n i)).prod (ρ n i)) ∂(gammaCell (a n i)).prod (ρ n i) =
      (n : ℝ)⁻¹*(((a n i : ℝ)*(1+(a n i : ℝ))*(∫ θ, φ θ s*φ θ t ∂ρ n i)-(a n i : ℝ)^2*((∫ θ, φ θ s ∂ρ n i)*(∫ θ, φ θ t ∂ρ n i)))
        -center a ρ φ n s*((a n i : ℝ)*∫ θ, φ θ t ∂ρ n i)-center a ρ φ n t*((a n i : ℝ)*∫ θ, φ θ s ∂ρ n i)+(a n i : ℝ)*(center a ρ φ n s*center a ρ φ n t)) := by
  let P := (gammaCell (a n i)).prod (ρ n i)
  have hm (t : T) : MemLp (fun z => term a ρ φ n z t) 2 P := by
    have h₁ : MemLp (fun θ => φ θ t-center a ρ φ n t) 2 (ρ n i) := (h.memLp n i t).sub (memLp_const _)
    exact (cell_memLp (a n i) h₁).const_mul _
  have h₂ : cov[fun z => term a ρ φ n z s,fun z => term a ρ φ n z t;P] = _ := covariance_eq_sub (hm s) (hm t)
  refine Eq.trans (show _ = cov[fun z => term a ρ φ n z s,fun z => term a ρ φ n z t;P] from rfl) (h₂.trans ?_)
  have hi (t : T) : Integrable (fun θ => φ θ t) (ρ n i) := (h.memLp n i t).integrable one_le_two
  have h₃ : ∫ z, term a ρ φ n z s*term a ρ φ n z t ∂P = (n : ℝ)⁻¹*((a n i : ℝ)*(1+(a n i : ℝ))*∫ θ, (φ θ s-center a ρ φ n s)*(φ θ t-center a ρ φ n t) ∂ρ n i) := by
    rw [← integral_prod_gammaCell_eq,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h₄ : (√(n : ℝ))⁻¹*(√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by rw [← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg n)]
    dsimp only [term]
    rw [← h₄]
    ring
  have h₅ : ∫ θ, (φ θ s-center a ρ φ n s)*(φ θ t-center a ρ φ n t) ∂ρ n i = (∫ θ, φ θ s*φ θ t ∂ρ n i)-center a ρ φ n s*(∫ θ, φ θ t ∂ρ n i)-center a ρ φ n t*(∫ θ, φ θ s ∂ρ n i)+center a ρ φ n s*center a ρ φ n t := by
    have h₆ : Integrable (fun θ => φ θ s*φ θ t) (ρ n i) := (h.memLp n i s).integrable_mul (h.memLp n i t)
    have h₇ (θ : Θ) : (φ θ s-center a ρ φ n s)*(φ θ t-center a ρ φ n t) = φ θ s*φ θ t-center a ρ φ n s*φ θ t-center a ρ φ n t*φ θ s+center a ρ φ n s*center a ρ φ n t := by ring
    simp only [h₇]
    have h₈ : Integrable (fun θ => φ θ s*φ θ t-center a ρ φ n s*φ θ t) (ρ n i) := h₆.sub ((hi t).const_mul _)
    have h₉ : Integrable (fun θ => φ θ s*φ θ t-center a ρ φ n s*φ θ t-center a ρ φ n t*φ θ s) (ρ n i) := h₈.sub ((hi s).const_mul _)
    rw [integral_add h₉ (integrable_const _),integral_sub h₈ ((hi s).const_mul _),integral_sub h₆ ((hi t).const_mul _),integral_const_mul,integral_const_mul]
    simp
  change (∫ z, term a ρ φ n z s*term a ρ φ n z t ∂P)-(∫ z, term a ρ φ n z s ∂P)*(∫ z, term a ρ φ n z t ∂P) = _
  rw [h₃,h₅,h.term_mean_eq,h.term_mean_eq]
  have h₄ : (√(n : ℝ))⁻¹*(√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by rw [← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [mul_mul_mul_comm,h₄]
  ring

theorem sum_split {k : ℕ} (q x y p : Fin k → ℝ) (c d e : ℝ) : ∑ i, (q i-c*x i-d*y i+p i*e) = ∑ i, q i-c*∑ i, x i-d*∑ i, y i+(∑ i, p i)*e := by
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul]

theorem Conditions.tendsto_covariance (h : Conditions a ρ φ H B V μ) (s t : T) :
    Tendsto (fun n => ∑ i, ∫ z, (term a ρ φ n z s-∫ z', term a ρ φ n z' s ∂(gammaCell (a n i)).prod (ρ n i))*(term a ρ φ n z t-∫ z', term a ρ φ n z' t ∂(gammaCell (a n i)).prod (ρ n i)) ∂(gammaCell (a n i)).prod (ρ n i)) atTop (𝓝 (V s t-μ s*μ t)) := by
  have h₁ :=
      ((((h.second s t).sub ((h.tendsto_center s).mul (h.mean t))).sub
        ((h.tendsto_center t).mul (h.mean s))).add
          (h.total.mul ((h.tendsto_center s).mul (h.tendsto_center t))))
  rw [show V s t-μ s*μ t-μ t*μ s+1*(μ s*μ t) = V s t-μ s*μ t by ring] at h₁
  refine h₁.congr fun n => ?_
  simp only [h.term_covariance_eq]
  rw [← Finset.mul_sum]
  refine Eq.trans ?_ (congrArg ((n : ℝ)⁻¹*·) (sum_split (fun i => (a n i : ℝ)*(1+(a n i : ℝ))*(∫ θ, φ θ s*φ θ t ∂ρ n i)-(a n i : ℝ)^2*((∫ θ, φ θ s ∂ρ n i)*(∫ θ, φ θ t ∂ρ n i))) (fun i => (a n i : ℝ)*∫ θ, φ θ t ∂ρ n i) (fun i => (a n i : ℝ)*∫ θ, φ θ s ∂ρ n i) (fun i => (a n i : ℝ)) _ _ _)).symm
  ring

/-- The Lindeberg condition for the terms. -/
theorem Conditions.tendsto_lindeberg (h : Conditions a ρ φ H B V μ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => ∑ i, ∫ z, {x : ℝ | η < x}.indicator (fun x => x^2) (termEnvelope a ρ H n z) ∂(gammaCell (a n i)).prod (ρ n i)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.exists_eventually_centerBound_le
  let D := max B 0
  have hB : 0 ≤ D := le_max_right _ _
  have hD : 1+D ≠ 0 := by positivity
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∑ i, ∫ z, {x : ℝ | η < x}.indicator (fun x => x^2) (termEnvelope a ρ H n z) ∂(gammaCell (a n i)).prod (ρ n i) ≤ ε := by
    intro ε hε
    obtain ⟨R₀,hR₀,hR₁⟩ := h.tail (ε/(8*(1+D))) (by positivity)
    let R := max R₀ C
    have hR : 0 < R := lt_max_of_lt_left hR₀
    let K := 2*((1+D)*(2+D)*(2*R)^3/η)
    have hK : 0 ≤ K := by positivity
    have h₁ : Tendsto (fun n : ℕ => K*(√(n : ℝ))⁻¹) atTop (𝓝 0) := by
      have h₂ : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using h₂.inv_tendsto_atTop.const_mul K
    filter_upwards [hR₁,hC,h₁.eventually (gt_mem_nhds (half_pos hε)),h.total.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),eventually_gt_atTop 0] with n h₂ h₃ h₄ h₅ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn'
    have hs' : ((√(n : ℝ))⁻¹)^2 = (n : ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt hn'.le]
    have h₆ (i : Fin (m n)) : ∫ z, {x : ℝ | η < x}.indicator (fun x => x^2) (termEnvelope a ρ H n z) ∂(gammaCell (a n i)).prod (ρ n i) ≤
        (n : ℝ)⁻¹*((1+D)*4*((a n i : ℝ)*∫ θ, excess R₀ (H θ) ∂ρ n i)+(a n i : ℝ)*((1+D)*(2+D)*((2*R)^3/(η*√(n : ℝ))))) := by
      let g (θ : Θ) : ℝ := H θ+centerBound a ρ H n
      have hg₀ (θ : Θ) : 0 ≤ g θ := add_nonneg (h.envelope_nonneg θ) (h.centerBound_nonneg n)
      have hg : MemLp g 2 (ρ n i) := h.shifted_memLp n i
      have hr : 0 < η*√(n : ℝ) := mul_pos hη hs
      have h₇ : ∫ z, {x : ℝ | η < x}.indicator (fun x => x^2) (termEnvelope a ρ H n z) ∂(gammaCell (a n i)).prod (ρ n i) = (n : ℝ)⁻¹*∫ z, {x : ℝ | η*√(n : ℝ) < x}.indicator (fun x => x^2) (z.1*g z.2) ∂(gammaCell (a n i)).prod (ρ n i) := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((gammaCell_support (a n i)).mono fun _ h => h.1)] with z hz
        change excess η ((√(n : ℝ))⁻¹*(abs z.1*g z.2)) = (n : ℝ)⁻¹*excess (η*√(n : ℝ)) (z.1*g z.2)
        rw [excess_eq (inv_pos.mpr hs),hs',div_inv_eq_mul,abs_of_nonneg hz]
      rw [h₇]
      refine mul_le_mul_of_nonneg_left
          ((integral_prod_gammaCell_le (a n i) hg hg₀ hr (by positivity : 0 < 2*R)).trans ?_)
            (inv_nonneg.mpr hn'.le)
      have h₈ : (a n i : ℝ) ≤ D := (h.bounded n i).trans (le_max_left _ _)
      have h₉ : 0 ≤ (a n i : ℝ) := (a n i).coe_nonneg
      have h₁₀ : ∫ θ, {x : ℝ | 2*R < x}.indicator (fun x => x^2) (g θ) ∂ρ n i ≤ 4*∫ θ, excess R₀ (H θ) ∂ρ n i := by
        rw [← integral_const_mul]
        refine integral_mono (integrable_tail hg _) ((integrable_tail (h.square n i) R₀).const_mul 4) fun θ => ?_
        exact (excess_add_le hR.le (h₃.trans (le_max_right _ _))).trans
            (mul_le_mul_of_nonneg_left (excess_anti (le_max_left _ _) _) (by norm_num))
      have h₁₁ : 0 ≤ ∫ θ, excess R₀ (H θ) ∂ρ n i := integral_nonneg fun θ => excess_nonneg _ _
      refine add_le_add ?_ ?_
      · calc (a n i : ℝ)*(1+a n i)*∫ θ, {x : ℝ | 2*R < x}.indicator (fun x => x^2) (g θ) ∂ρ n i ≤ (a n i : ℝ)*(1+D)*(4*∫ θ, excess R₀ (H θ) ∂ρ n i) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h₉) h₁₀ (integral_nonneg fun θ => excess_nonneg _ _) (by positivity)
          _ = _ := by ring
      · have h₁₂ : (a n i : ℝ)*(1+a n i)*(2+a n i) ≤ (a n i : ℝ)*(1+D)*(2+D) := by gcongr
        exact (mul_le_mul_of_nonneg_right h₁₂ (by positivity)).trans_eq (by ring)
    refine (Finset.sum_le_sum fun i _ => h₆ i).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
    have h₁₃ : (n : ℝ)⁻¹*((1+D)*4*(∑ i, (a n i : ℝ)*∫ θ, excess R₀ (H θ) ∂ρ n i)+(∑ i, (a n i : ℝ))*((1+D)*(2+D)*((2*R)^3/(η*√(n : ℝ))))) =
        (1+D)*4*((∑ i, (a n i : ℝ)*∫ θ, excess R₀ (H θ) ∂ρ n i)/n)+((∑ i, (a n i : ℝ))/n)*((1+D)*(2+D)*(2*R)^3/η)*(√(n : ℝ))⁻¹ := by
      have h₁₆ : (2*R)^3/(η*√(n : ℝ)) = (2*R)^3/η*(√(n : ℝ))⁻¹ := by rw [← div_div,div_eq_mul_inv]
      rw [h₁₆]
      ring
    rw [h₁₃]
    have h₁₄ : (1+D)*4*((∑ i, (a n i : ℝ)*∫ θ, excess R₀ (H θ) ∂ρ n i)/n) ≤ ε/2 := by
      refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq ?_
      rw [mul_div_assoc',mul_comm (8 : ℝ),mul_assoc,mul_div_mul_left _ _ hD]
      ring
    have h₁₅ : ((∑ i, (a n i : ℝ))/n)*((1+D)*(2+D)*(2*R)^3/η)*(√(n : ℝ))⁻¹ ≤ K*(√(n : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₅.le (by positivity)) (inv_nonneg.mpr hs.le)
    linarith
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (Finset.sum_nonneg fun i _ => integral_nonneg fun z => indicator_nonneg (fun _ _ => sq_nonneg _) _),fun b hb => ?_⟩
  filter_upwards [key (b/2) (half_pos hb)] with n hn using hn.trans_lt (half_lt_self hb)

/-- The finite-dimensional limits of the scaled sums. -/
theorem Conditions.weakConv_rowLaw [Nonempty T] (h : Conditions a ρ φ H B V μ) (k : ℕ)
    (c : Fin k → T) :
    WeakConv (fun n => rowLaw a ρ n) (fun n x => coordVec c (toLInf (scaledSum a ρ φ n x))) atTop (multivariateGaussian 0 (Matrix.of fun j l => V (c j) (c l)-μ (c j)*μ (c l))) := by
  refine weakConv_coordVec_multivariateGaussian_of_lindeberg_envelope
      (P := fun n i => (gammaCell (a n i)).prod (ρ n i)) (Z := fun n _ z t => term a ρ φ n z t)
        (fun n i t => ?_) (fun n x t => h.toLInf_scaledSum_eq_sum n x t)
          (fun n _ => termEnvelope a ρ H n) (fun n i => h.envelope_memLp n i)
            (fun n i z t => h.term_le n z t) (fun η hη => h.tendsto_lindeberg hη)
              (fun s t => h.tendsto_covariance s t) k c
  exact (measurable_fst.mul (((h.measurable t).comp measurable_snd).sub_const _)).const_mul _

end NonparametricBayes.DirichletAverages
end
