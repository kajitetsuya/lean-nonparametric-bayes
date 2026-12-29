/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.TrigFeatures

/-! # The local geometry of location mixtures
Used for Ascolani (2026), arXiv:2606.29109v1, Theorem 2 and Corollary 1, PDF p. 6–8, in place of Theorem 3.10 of Gassiat and van Handel (2014). Let the true mixing measure have finitely many atoms, and let the mixing measures live on a compact set. If the means of finitely many bounded functions under a mixture are close to the means under the true mixture, then the mixing measure is close to the true one near each atom: the mass, the mean, and the second moment are close, and little mass is far from all atoms. The kernel is any probability measure.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace NonparametricBayes.MixtureGeometry
open TrigInversion TrigFeatures

universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {κ : Type u} [Fintype κ] [DecidableEq κ]
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E} {t δ : ℝ} {a : κ → E} {K : Set E}

/-- The mixing measure is close to the measure with the atoms `a k` and the masses `w k`. -/
structure Close [MeasurableSpace E] (P : Measure E) (a : κ → E) (w : κ → ℝ) (δ ε : ℝ) : Prop where
  outside : P.real {θ | ∀ k, δ ≤ ‖θ-a k‖} ≤ ε
  mass : ∀ k, abs (P.real (Metric.ball (a k) δ)-w k) ≤ ε
  mean : ∀ k, ‖∫ θ in Metric.ball (a k) δ, (θ-a k) ∂P‖ ≤ ε
  spread : ∀ k, ∫ θ in Metric.ball (a k) δ, ‖θ-a k‖^2 ∂P ≤ ε

omit [FiniteDimensional ℝ E] in
/-- The product of all bowls is at least a multiple of the squared distance to the nearest atom. -/
theorem exists_lower (ht : 0 < t) (hδ : 0 < δ) (hs : ∀ j k, j ≠ k → 2*δ ≤ ‖a j-a k‖) (hR : ∀ θ ∈ K, ∀ k, t*‖θ-a k‖ ≤ Real.pi) :
    ∃ c, 0 < c ∧ ∀ θ ∈ K, (∀ k, ‖θ-a k‖ < δ → c*‖θ-a k‖^2 ≤ basin b t a Finset.univ θ) ∧ ((∀ k, δ ≤ ‖θ-a k‖) → c ≤ basin b t a Finset.univ θ) := by
  set z := 2/Real.pi^2*t^2 with hz
  have hz₀ : 0 < z := by have := Real.pi_pos; positivity
  refine ⟨min (z*(z*δ^2)^(Fintype.card κ-1)) ((z*δ^2)^Fintype.card κ),by positivity,fun θ hθ => ⟨fun k hk => ?_,fun h => ?_⟩⟩
  · have h₁ : ∀ j ∈ Finset.univ.erase k, δ ≤ ‖θ-a j‖ := fun j hj => by
      have h₂ := hs j k (Finset.ne_of_mem_erase hj)
      have h₃ : ‖a j-a k‖ ≤ ‖θ-a j‖+‖θ-a k‖ := by
        rw [norm_sub_rev θ (a j)]
        exact (norm_sub_le_norm_sub_add_norm_sub _ θ _)
      linarith
    have h₂ := two_le_basin b t a ht hδ.le (fun j _ => hR θ hθ j) h₁
    rw [Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ] at h₂
    have h₃ := two_le_bowl b t ht (hR θ hθ k)
    have h₄ : basin b t a Finset.univ θ = bowl b t (a k) θ*basin b t a (Finset.univ.erase k) θ := (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    rw [h₄]
    calc _ ≤ z*(z*δ^2)^(Fintype.card κ-1)*‖θ-a k‖^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ = z*‖θ-a k‖^2*(z*δ^2)^(Fintype.card κ-1) := by ring
      _ ≤ _ := mul_le_mul h₃ h₂ (by positivity) (bowl_nonneg b t _ _)
  · have h₂ := two_le_basin b t a ht hδ.le (s := Finset.univ) (fun j _ => hR θ hθ j) fun j _ => h j
    rw [Finset.card_univ] at h₂
    exact (min_le_right _ _).trans h₂

/-- An affine feature is close to the affine function on one ball, with an error of the size of the product of all bowls. -/
theorem exists_feature (hK : IsCompact K) (ht : 0 < t) (hδ : 0 < δ) (hs : ∀ j k, j ≠ k → 2*δ ≤ ‖a j-a k‖) (haK : ∀ k, a k ∈ K) (hR : ∀ θ ∈ K, ∀ k, t*‖θ-a k‖ ≤ Real.pi) (k : κ) (α : ℝ) (u : E) :
    ∃ C, 0 ≤ C ∧ (∀ θ ∈ K, abs (affine b t a k α u θ-(Metric.ball (a k) δ).indicator (fun θ => α+⟪u,θ-a k⟫) θ) ≤ C*basin b t a Finset.univ θ) ∧ ∀ j, affine b t a k α u (a j) = if j = k then α else 0 := by
  obtain ⟨c,hc,h⟩ := exists_lower (b := b) ht hδ hs hR
  have hk : basin b t a (Finset.univ.erase k) (a k) ≠ 0 := by
    have h₁ :=
        two_le_basin b t a ht hδ.le (s := Finset.univ.erase k) (θ := a k)
          (fun j _ => hR _ (haK k) j) fun j hj => by
      have h₂ := hs k j (Finset.ne_of_mem_erase hj).symm
      linarith
    have := Real.pi_pos
    exact (lt_of_lt_of_le (by positivity) h₁).ne'
  obtain ⟨C₁,hC₁,h₁⟩ := exists_affine_near b t a hK α u ht.ne' hk
  have h₂ : ∀ j, ∃ C, 0 ≤ C ∧ (j ≠ k → ∀ θ ∈ K, abs (affine b t a k α u θ) ≤ C*‖θ-a j‖^2) := fun j => by
    by_cases hj : j = k
    · exact ⟨0,le_rfl,fun h => absurd hj h⟩
    · obtain ⟨C,hC,h⟩ := exists_affine_far b t a hK hj α u
      exact ⟨C,hC,fun _ => h⟩
  choose C₂ hC₂ h₂ using h₂
  obtain ⟨B,hB⟩ :=
      hK.exists_bound_of_continuousOn (contDiff_affine_smooth b t a k α u).continuous.continuousOn
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB _ (haK k))
  have hS : 0 ≤ ∑ j, C₂ j := Finset.sum_nonneg fun j _ => hC₂ j
  have hD {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ C₁+∑ j, C₂ j+B) (hy : c*y ≤ z) (hy₀ : 0 ≤ y) : x*y ≤ (C₁+∑ j, C₂ j+B)/c*z := by
    calc x*y ≤ (C₁+∑ j, C₂ j+B)*y := mul_le_mul_of_nonneg_right hxy hy₀
      _ = (C₁+∑ j, C₂ j+B)/c*(c*y) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)
  refine ⟨(C₁+∑ j, C₂ j+B)/c,by positivity,fun θ hθ => ?_,fun j => ?_⟩
  · by_cases hθk : ‖θ-a k‖ < δ
    · rw [indicator_of_mem (by simpa [dist_eq_norm] using hθk)]
      exact (h₁ θ hθ).trans (hD hC₁ (by linarith) ((h θ hθ).1 k hθk) (sq_nonneg _))
    · rw [indicator_of_notMem (by simpa [dist_eq_norm] using hθk),sub_zero]
      by_cases hj : ∃ j, ‖θ-a j‖ < δ
      · obtain ⟨j,hj⟩ := hj
        have hjk : j ≠ k := fun h => hθk (h ▸ hj)
        have h₃ : C₂ j ≤ ∑ j, C₂ j := Finset.single_le_sum (fun j _ => hC₂ j) (Finset.mem_univ j)
        exact (h₂ j hjk θ hθ).trans (hD (hC₂ j) (by linarith) ((h θ hθ).1 j hj) (sq_nonneg _))
      · have h₃ := (h θ hθ).2 fun j => not_lt.mp fun h => hj ⟨j,h⟩
        have h₄ := hD (y := 1) (z := basin b t a Finset.univ θ) hB₀ (by linarith) (by rwa [mul_one]) zero_le_one
        rw [mul_one] at h₄
        exact (hB θ hθ).trans h₄
  · split_ifs with hj
    · rw [hj,affine_self b t a α u hk]
    · have h₃ := h₂ j hj (a j) (haK j)
      rw [sub_self,norm_zero,zero_pow two_ne_zero,mul_zero] at h₃
      exact abs_nonpos_iff.mp h₃

/-- The features: the product of all bowls, the approximate indicators of the balls, and the approximate coordinates in the balls. -/
def feature (b : OrthonormalBasis ι ℝ E) (t : ℝ) (a : κ → E) : Option (κ × Option ι) → E → ℝ
  | none => basin b t a Finset.univ
  | some (k,none) => affine b t a k 1 0
  | some (k,some d) => affine b t a k 0 (b d)

omit [FiniteDimensional ℝ E] in
theorem feature_mem (ht : 0 ≤ t) (j : Option (κ × Option ι)) : (fun θ => (feature b t a j θ : ℂ)) ∈ trig E (Fintype.card κ*t+t) := by
  match j with
  | none => exact trig_mono (le_add_of_nonneg_right ht) (by rw [← Finset.card_univ]; exact basin_mem b t a ht Finset.univ)
  | some (k,none) => exact affine_mem b t a ht k 1 0
  | some (k,some d) => exact affine_mem b t a ht k 0 (b d)

omit [FiniteDimensional ℝ E] in
theorem continuous_feature (j : Option (κ × Option ι)) : Continuous (feature b t a j) := by
  match j with
  | none => exact (contDiff_basin_smooth b t a _).continuous
  | some (k,none) => exact (contDiff_affine_smooth b t a k 1 0).continuous
  | some (k,some d) => exact (contDiff_affine_smooth b t a k 0 (b d)).continuous

variable [MeasurableSpace E] [BorelSpace E]

/-- If the means of the features are close, the mixing measure is close to the measure with finitely many atoms. -/
theorem exists_close (hK : IsCompact K) (ht : 0 < t) (hδ : 0 < δ) (hs : ∀ j k, j ≠ k → 2*δ ≤ ‖a j-a k‖) (haK : ∀ k, a k ∈ K) (hR : ∀ θ ∈ K, ∀ k, t*‖θ-a k‖ ≤ Real.pi) :
    ∃ C, 0 ≤ C ∧ ∀ (P : Measure E) [IsProbabilityMeasure P], (∀ᵐ θ ∂P, θ ∈ K) → ∀ (w : κ → ℝ) (ε : ℝ), (∀ j, abs (∫ θ, feature b t a j θ ∂P-∑ k, w k*feature b t a j (a k)) ≤ ε) → Close P a w δ (C*ε) := by
  obtain ⟨c,hc,h⟩ := exists_lower (b := b) ht hδ hs hR
  have hf (k : κ) (α : ℝ) (u : E) := exists_feature (b := b) hK ht hδ hs haK hR k α u
  choose C hC hC₁ hC₂ using hf
  set A := ∑ k, C k 1 0 with hA
  set D := ∑ k, ∑ d, C k 0 (b d) with hD
  have hA₀ : 0 ≤ A := Finset.sum_nonneg fun k _ => hC k _ _
  have hD₀ : 0 ≤ D := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun d _ => hC k _ _
  refine ⟨1/c+(1+A)+Fintype.card ι*(1+D),by positivity,fun P _ hP w ε hε => ?_⟩
  set φ := basin b t a Finset.univ with hφ
  have hφ₀ : ∀ θ, 0 ≤ φ θ := basin_nonneg b t a _
  have hi {g : E → ℝ} (hg : Continuous g) : Integrable g P := by
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound hg.aestronglyMeasurable B (hP.mono hB)
  have iφ : Integrable φ P := hi (continuous_feature none)
  have h₀ : ∫ θ, φ θ ∂P ≤ ε := by
    have h₁ := hε none
    have h₂ : ∑ k, w k*feature b t a none (a k) = 0 := Finset.sum_eq_zero fun k _ => by rw [feature,basin_zero b t a (Finset.mem_univ k),mul_zero]
    rw [h₂,sub_zero] at h₁
    exact (le_abs_self _).trans h₁
  have hε₀ : 0 ≤ ε := (integral_nonneg hφ₀).trans h₀
  have hB (k : κ) : MeasurableSet (Metric.ball (a k) δ) := Metric.isOpen_ball.measurableSet
  have hg (k : κ) (α : ℝ) (u : E) (h₁ : abs (∫ θ, affine b t a k α u θ ∂P-∑ j, w j*affine b t a k α u (a j)) ≤ ε) : abs (∫ θ in Metric.ball (a k) δ, (α+⟪u,θ-a k⟫) ∂P-w k*α) ≤ (1+C k α u)*ε := by
    have h₂ : ∑ j, w j*affine b t a k α u (a j) = w k*α := by simp [hC₂]
    rw [h₂] at h₁
    have cg : Continuous fun θ => α+⟪u,θ-a k⟫ := by fun_prop
    have h₃ : abs (∫ θ, affine b t a k α u θ ∂P-∫ θ in Metric.ball (a k) δ, (α+⟪u,θ-a k⟫) ∂P) ≤ C k α u*ε := by
      rw [← integral_indicator (hB k),
          ← integral_sub (hi (contDiff_affine_smooth b t a k α u).continuous)
            ((hi cg).indicator (hB k))]
      calc _ ≤ ∫ θ, abs (affine b t a k α u θ-(Metric.ball (a k) δ).indicator (fun θ => α+⟪u,θ-a k⟫) θ) ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ θ, C k α u*φ θ ∂P :=
          integral_mono_ae
            ((hi (contDiff_affine_smooth b t a k α u).continuous).sub
              ((hi cg).indicator (hB k))).abs (iφ.const_mul _) (hP.mono fun θ hθ => hC₁ k α u θ hθ)
        _ = C k α u*∫ θ, φ θ ∂P := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h₀ (hC k α u)
    have h₄ := abs_le.mp h₁
    have h₅ := abs_le.mp h₃
    exact abs_le.mpr ⟨by linarith [h₄.1,h₅.2],by linarith [h₄.2,h₅.1]⟩
  have q₁ : 1/c*ε ≤ (1/c+(1+A)+Fintype.card ι*(1+D))*ε := mul_le_mul_of_nonneg_right (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) hε₀
  have q₂ : (1+A)*ε ≤ (1/c+(1+A)+Fintype.card ι*(1+D))*ε := mul_le_mul_of_nonneg_right (by linarith [(by positivity : 0 ≤ 1/c),(by positivity : 0 ≤ (Fintype.card ι : ℝ)*(1+D))]) hε₀
  have q₃ : Fintype.card ι*(1+D)*ε ≤ (1/c+(1+A)+Fintype.card ι*(1+D))*ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hε₀
  have hφc (s : Set E) (hs : MeasurableSet s) {g : E → ℝ} (hg : IntegrableOn g s P) (h₁ : ∀ θ ∈ K, θ ∈ s → c*g θ ≤ φ θ) : ∫ θ in s, g θ ∂P ≤ 1/c*ε := by
    have h₂ : ∫ θ in s, g θ ∂P ≤ ∫ θ in s, 1/c*φ θ ∂P := by
      refine setIntegral_mono_on_ae hg (iφ.const_mul _).integrableOn hs (hP.mono fun θ hθ hθs => ?_)
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ hc,mul_comm]
      exact h₁ θ hθ hθs
    refine h₂.trans ((setIntegral_le_integral (iφ.const_mul _) (ae_of_all _ fun θ => mul_nonneg (by positivity) (hφ₀ θ))).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h₀ (by positivity)
  refine ⟨?_,fun k => ?_,fun k => ?_,fun k => ?_⟩
  · have hm : MeasurableSet {θ : E | ∀ k, δ ≤ ‖θ-a k‖} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
    have h₁ := hφc _ hm (g := fun _ => 1) (integrable_const 1).integrableOn fun θ hθ hθs => by rw [mul_one]; exact (h θ hθ).2 hθs
    rw [setIntegral_const,smul_eq_mul,mul_one] at h₁
    exact h₁.trans q₁
  · have h₁ := hg k 1 0 (hε (some (k,none)))
    simp only [inner_zero_left,add_zero,mul_one] at h₁
    rw [setIntegral_const,smul_eq_mul,mul_one] at h₁
    have h₂ : C k 1 0 ≤ A := Finset.single_le_sum (f := fun k => C k 1 0) (fun k _ => hC k _ _) (Finset.mem_univ k)
    exact (h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hε₀)).trans q₂
  · have ig : IntegrableOn (fun θ => θ-a k) (Metric.ball (a k) δ) P := by
      obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := fun θ => θ-a k) (by fun_prop)
      exact (Integrable.of_bound (by fun_prop) B (hP.mono hB)).integrableOn
    set m := ∫ θ in Metric.ball (a k) δ, (θ-a k) ∂P
    have h₁ (d : ι) : ‖⟪b d,m⟫ • b d‖ ≤ (1+D)*ε := by
      have h₂ := hg k 0 (b d) (hε (some (k,some d)))
      simp only [zero_add,mul_zero,sub_zero] at h₂
      rw [integral_inner ig (b d)] at h₂
      have h₃ : C k 0 (b d) ≤ D := (Finset.single_le_sum (f := fun d => C k 0 (b d)) (fun d _ => hC k _ _) (Finset.mem_univ d)).trans (Finset.single_le_sum (f := fun k => ∑ d, C k 0 (b d)) (fun k _ => Finset.sum_nonneg fun d _ => hC k _ _) (Finset.mem_univ k))
      rw [norm_smul,b.norm_eq_one,mul_one]
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hε₀)
    have h₂ : ‖m‖ ≤ Fintype.card ι*((1+D)*ε) := by
      conv_lhs => rw [← b.sum_repr m]
      simp only [b.repr_apply_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun d _ => h₁ d).trans (le_of_eq ?_))
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (h₂.trans (le_of_eq (by ring))).trans q₃
  · exact (hφc _ (hB k) (hi (by fun_prop : Continuous fun θ => ‖θ-a k‖^2)).integrableOn fun θ hθ hθs => (h θ hθ).1 k (by simpa [dist_eq_norm] using hθs)).trans q₁

/-- **The local geometry of location mixtures.** Finitely many bounded continuous functions of an observation control the mixing measure near its true value. The kernel is any probability measure. -/
theorem exists_control (μ : Measure E) [IsProbabilityMeasure μ] (hK : IsCompact K) (hδ : 0 < δ) (hs : ∀ j k, j ≠ k → 2*δ ≤ ‖a j-a k‖) (haK : ∀ k, a k ∈ K) :
    ∃ (n : ℕ) (T : Fin n → E → ℝ) (B C : ℝ), 0 ≤ C ∧ (∀ j, Continuous (T j)) ∧ (∀ j x, abs (T j x) ≤ B) ∧
      ∀ (P : Measure E) [IsProbabilityMeasure P], (∀ᵐ θ ∂P, θ ∈ K) → ∀ (w : κ → ℝ) (ε : ℝ),
        (∀ j, abs (∫ θ, ∫ x, T j (θ+x) ∂μ ∂P-∑ k, w k*∫ x, T j (a k+x) ∂μ) ≤ ε) → Close P a w δ (C*ε) := by
  obtain ⟨r,hr,hμ⟩ := exists_charFun_ne_zero μ
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  let R₁ := 2*max R 0+1
  have hR₁ : 0 < R₁ := by positivity
  let t := min (r/(Fintype.card κ+1)) (Real.pi/R₁)
  have ht : 0 < t := lt_min (by positivity) (div_pos Real.pi_pos hR₁)
  have hn (θ : E) (hθ : θ ∈ K) : ‖θ‖ ≤ max R 0 := (by simpa using hR hθ : ‖θ‖ ≤ R).trans (le_max_left _ _)
  have h₁ : ∀ θ ∈ K, ∀ k, t*‖θ-a k‖ ≤ Real.pi := fun θ hθ k => by
    have h₂ : ‖θ-a k‖ ≤ R₁ := (norm_sub_le _ _).trans (by linarith [hn θ hθ,hn _ (haK k)])
    calc t*‖θ-a k‖ ≤ Real.pi/R₁*R₁ := mul_le_mul (min_le_right _ _) h₂ (norm_nonneg _) (by positivity)
      _ = Real.pi := div_mul_cancel₀ _ hR₁.ne'
  have h₂ : Fintype.card κ*t+t ≤ r := by
    have h₃ : t ≤ r/(Fintype.card κ+1) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h₃
    linarith
  let b := stdOrthonormalBasis ℝ E
  have h₃ (j : Option (κ × Option (Fin (Module.finrank ℝ E)))) := exists_real_estimate (μ := μ) (fun ξ hξ => hμ ξ (hξ.trans h₂)) (feature_mem (b := b) (a := a) ht.le j)
  choose T hT hB hT₁ using h₃
  choose B hB using hB
  obtain ⟨C,hC,h⟩ := exists_close (b := b) hK ht hδ hs haK h₁
  let e := Fintype.equivFin (Option (κ × Option (Fin (Module.finrank ℝ E))))
  refine ⟨_,fun j => T (e.symm j),∑ j, abs (B j),C,hC,fun j => hT _,fun j x => ?_,fun P _ hP w ε hε => h P hP w ε fun j => ?_⟩
  · exact (hB _ x).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => abs (B j)) (fun j _ => abs_nonneg _) (Finset.mem_univ _)))
  · have h₄ := hε (e j)
    simpa only [Equiv.symm_apply_apply,hT₁] using h₄

end NonparametricBayes.MixtureGeometry
end
