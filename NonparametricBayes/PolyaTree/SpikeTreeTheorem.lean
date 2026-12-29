/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeWeights
public import NonparametricBayes.PolyaTree.HaarScale
public import NonparametricBayes.PolyaTree.DyadicIntegral
public import NonparametricBayes.PolyaTree.DyadicUniform

/-! # Spike-and-slab trees over classes of Haar coefficients
Castillo and Mismer, arXiv:1911.12106v2, (3), (4), and Theorem 2, pp. 3 and 9 of the PDF. The density is bounded away from zero and infinity almost everywhere, and its Haar coefficients decay at the rate 2^(-l(α+1/2)). Discontinuous densities are allowed. The exponent α can exceed one, and the class is then defined by the decay of the Haar coefficients, not by smoothness. The slab is any beta law. The loss is the essential supremum. The conclusion holds for every version of the posterior, uniformly over the class.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal unitInterval Topology
namespace NonparametricBayes

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {code : X → ℕ → Bool} {f : X → ℝ} {α H c C : ℝ}

/-- The Haar function of a cell, positive on the left child. -/
def codedHaar (code : X → ℕ → Bool) (l : List Bool) (x : X) : ℝ :=
  (√2)^l.length*((code ⁻¹' binaryCell (false::l)).indicator 1 x-(code ⁻¹' binaryCell (true::l)).indicator 1 x)

/-- A bounded density with decaying Haar coefficients. -/
structure HaarRegular (μ : Measure X) (code : X → ℕ → Bool) (f : X → ℝ) (α H c C : ℝ) : Prop where
  density : IsUnitDensity μ f
  range : ∀ᵐ x ∂μ, f x ∈ Icc c C
  decay : ∀ l : List Bool, |∫ x, f x*codedHaar code l x ∂μ| ≤ H*((2:ℝ)^(-(α+1/2)))^l.length

theorem binaryMass_eq (h : IsUnitDensity μ f) (hc : Measurable code) (l : List Bool) :
    binaryMass ((profileLaw μ f).map code) l = ∫ x in code ⁻¹' binaryCell l, f x ∂μ := by
  rw [binaryMass,measureReal_def,Measure.map_apply hc (measurableSet_binaryCell l)]
  exact h.measureReal_profileLaw_eq_integral_restrict (hc (measurableSet_binaryCell l))

/-- The Haar coefficients of a density are the scaled differences of cell masses. -/
theorem integral_codedHaar_eq_haarMass (h : IsUnitDensity μ f) (hc : Measurable code)
    (l : List Bool) :
    ∫ x, f x*codedHaar code l x ∂μ = haarMass (binaryMass ((profileLaw μ f).map code)) l := by
  have hs (b : Bool) : MeasurableSet (code ⁻¹' binaryCell (b::l)) := hc (measurableSet_binaryCell _)
  have h₁ (x : X) : f x*codedHaar code l x = (√2)^l.length*
      ((code ⁻¹' binaryCell (false::l)).indicator f x-(code ⁻¹' binaryCell (true::l)).indicator f x) := by
    unfold codedHaar
    simp only [indicator,Pi.one_apply]
    split <;> split <;> ring
  simp only [h₁]
  rw [integral_const_mul,integral_sub (h.2.2.1.indicator (hs _)) (h.2.2.1.indicator (hs _)),integral_indicator (hs _),
    integral_indicator (hs _),haarMass,binaryMass_eq h hc,binaryMass_eq h hc]

variable [IsProbabilityMeasure μ]

theorem HaarRegular.regularPathTruth_map_profileLaw (h : HaarRegular μ code f α H c C)
    (hc : Measurable code) (hμ : μ.map code = uniformPaths Bool)
    (hc₀ : 0 < c) : RegularPathTruth ((profileLaw μ f).map code) α c (max C (H/(2*c))) := by
  have hi := h.density.isProbabilityMeasure_profileLaw
  let P := (profileLaw μ f).map code
  have hP : IsProbabilityMeasure P := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  intro l
  let S := code ⁻¹' binaryCell l
  have hm (a : ℝ) : (∫ _x in S, a ∂μ)*2^l.length = a := by
    rw [setIntegral_const,smul_eq_mul,mul_right_comm,measureReal_preimage_binaryCell_eq_one hc hμ l,
        one_mul]
  have h₁ : c ≤ binaryMass P l*2^l.length := by
    rw [binaryMass_eq h.density hc]
    refine (hm c).symm.trans_le (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact setIntegral_mono_ae (integrable_const _).integrableOn h.density.2.2.1.integrableOn (h.range.mono fun _ hx => hx.1)
  have h₂ : binaryMass P l*2^l.length ≤ C := by
    rw [binaryMass_eq h.density hc]
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (hm C)
    exact setIntegral_mono_ae h.density.2.2.1.integrableOn (integrable_const _).integrableOn (h.range.mono fun _ hx => hx.2)
  refine ⟨⟨h₁,h₂.trans (le_max_left _ _)⟩,?_⟩
  have h₃ := h.decay l
  rw [integral_codedHaar_eq_haarMass h.density hc] at h₃
  change |haarMass (binaryMass P) l| ≤ _ at h₃
  let k := l.length
  let p := binaryMass P l
  have hp : 0 < p := pos_of_mul_pos_left (hc₀.trans_le h₁) (by positivity)
  have h₄ : haarMass (binaryMass P) l = (√2)^k*(2*p*(binaryTransition P l-1/2)) := by
    have h₅ := binaryMass_add P l
    have h₆ : p*binaryTransition P l = binaryMass P (false::l) := by
      rw [binaryTransition]
      exact mul_div_cancel₀ _ hp.ne'
    rw [haarMass]
    congr 1
    change _+_ = p at h₅
    linear_combination -2*h₆-h₅
  have h₅ : ((2:ℝ)^(-(α+1/2)))^k = ((2:ℝ)^(-α))^k*((√2)^k)⁻¹ := by
    rw [neg_add,rpow_add two_pos,mul_pow,rpow_neg two_pos.le (1/2),← sqrt_eq_rpow,inv_pow]
  have h₆ : (√2)^k*(√2)^k = 2^k := by rw [← mul_pow,mul_self_sqrt two_pos.le]
  have h₇ : 0 < (√2)^k := by positivity
  let b := ((2:ℝ)^(-α))^k
  let t := |binaryTransition P l-1/2|
  have h₈ : 2^k*(2*p*t) ≤ H*b := by
    change _ ≤ H*((2:ℝ)^(-(α+1/2)))^k at h₃
    rw [h₄,abs_mul,abs_of_pos h₇,abs_mul,abs_of_pos (by positivity : 0 < 2*p),h₅] at h₃
    have h := mul_le_mul_of_nonneg_left h₃ h₇.le
    rw [← mul_assoc,h₆] at h
    refine h.trans_eq ?_
    field_simp
    rfl
  have h₉ : 2*c*t ≤ H*b := by
    refine le_trans ?_ h₈
    have h : c*t ≤ p*2^k*t := mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)
    linarith
  have ha : t ≤ H/(2*c)*b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  exact ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

variable {ν : Measure (Bool → ℝ)} [IsProbabilityMeasure ν] {κ : ℝ} {w : ℕ → ℕ → I}
    {Γ : ℕ → Measure (ProbabilityMeasure X)} [∀ n, IsProbabilityMeasure (Γ n)]
    {S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X)} [∀ n, IsMarkovKernel (S n)]

/-- For one constant M, the expected posterior mass outside the ball of radius M(log n/n)^(α/(1+2α)) tends to zero uniformly over the class. The ball compares the densities of the absolutely continuous parts. The posterior draws here are absolutely continuous almost surely. -/
def UniformSupRate (μ : Measure X) (code : X → ℕ → Bool) (S : ∀ n : ℕ, Kernel (Fin n → X) (ProbabilityMeasure X))
    (α H c C : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ f : X → ℝ, HaarRegular μ code f α H c C →
    (S n ∘ₘ sampleLaw (profileLaw μ f) n) (densitySupBall μ (profileLaw μ f) (M*holderSupRate α n))ᶜ ≤ e n

/-- Contraction for general slabs and weights. -/
theorem uniformSupRate_spike_tree (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code)
    (hμ : μ.map code = uniformPaths Bool)
    (hα : 0 < α) (hc₀ : 0 < c) (hC : c ≤ C) (hν : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1)
    (ht : ∀ η > 0, η ≤ 1/2 → ∃ a > 0, ThickSlab ν η a) (hκ : 2*log 2 < κ) (hw : DecayingWeights w κ)
    (hd : ∀ n, ∃ D, ∀ k, D ≤ k → w n k = 0) (hΓ : ∀ n, (Γ n).map (lawCode code) = nodeLawPrior (spikeTree (w n) ν))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) : UniformSupRate μ code S α H c C := by
  let C₁ := max C (H/(2*c))
  have hC₁ : c ≤ C₁ := hC.trans (le_max_left _ _)
  have hC₀ : 0 < C₁ := hc₀.trans_le hC₁
  obtain ⟨a,ha,hν₁⟩ := ht (c/(4*C₁)) (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  obtain ⟨M,hM,e,he,h₁⟩ := exists_spike_rate hα hc₀ hC₀ hν ha hν₁ hκ hw
  refine ⟨M,hM,e,he,?_⟩
  filter_upwards [h₁] with n h₂ f hf
  obtain ⟨D,hD⟩ := hd n
  have hi := hf.density.isProbabilityMeasure_profileLaw
  have hi₁ : IsProbabilityMeasure ((profileLaw μ f).map code) :=
    ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  exact (node_density_error_le (T := profileLaw μ f) (interiorSplits_spikeTree (w n) hν)
      (finiteDepth_spikeTree hD ν) hc hg hμ (hΓ n)
    (withDensity_absolutelyContinuous _ _) (hS n) _).trans
      (h₂ _ (hf.regularPathTruth_map_profileLaw hc hμ hc₀))

/-- Theorem 2 of the source for normalized exponential weights and any beta slab. -/
theorem uniformSupRate_spike_normalized {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα : 0 < α) (hc₀ : 0 < c) (hC : c ≤ C) (hκ : 2*log 2 < κ)
    (hΓ : ∀ n, (Γ n).map (lawCode code) =
      nodeLawPrior (spikeTree (normalizedWeight κ (balancedDepth n)) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) : UniformSupRate μ code S α H c C :=
  uniformSupRate_spike_tree hc hg hμ hα hc₀ hC (dirichlet_interior ha)
      (fun _ h₁ h₂ => exists_beta_thick ha h₁ h₂) hκ
    (decayingWeights_normalizedWeight ((by positivity : 0 ≤ 2*log 2).trans_lt hκ)
      deepEnough_balancedDepth)
    (fun n => ⟨balancedDepth n,fun _ => normalizedWeight_zero⟩) hΓ hS

/-- The same rate for the weights of (28) and (29) in the source, which are one at the first levels and are not normalized. -/
theorem uniformSupRate_spike_flat {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hc : Measurable code)
    (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα : 0 < α) (hc₀ : 0 < c) (hC : c ≤ C) (hκ₀ : 0 < κ) (hκ : 2*log 2 < κ) {m : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/log n) atTop (𝓝 0))
    (hΓ : ∀ n, (Γ n).map (lawCode code) =
      nodeLawPrior (spikeTree (flatWeight κ hκ₀.le (m n) (balancedDepth n)) (dirichletLaw a)))
    (hS : ∀ n, IsPosterior (Γ n) (sampleIID X n) (S n)) : UniformSupRate μ code S α H c C :=
  uniformSupRate_spike_tree hc hg hμ hα hc₀ hC (dirichlet_interior ha)
      (fun _ h₁ h₂ => exists_beta_thick ha h₁ h₂) hκ
    (decayingWeights_flatWeight hκ₀ deepEnough_balancedDepth hm)
      (fun n => ⟨balancedDepth n,fun _ => flatWeight_zero⟩) hΓ hS

omit [∀ n, IsProbabilityMeasure (Γ n)] [∀ n, IsMarkovKernel (S n)] in
/-- On the unit interval the priors and their posteriors exist, and they contract at the stated rate. They are chosen before the class, so the result adapts to α. -/
theorem spikeSlabTree_contraction {a : Bool → ℝ≥0} (ha : ∀ i, 0 < a i) (hκ : 2*log 2 < κ) :
    ∃ G : ℕ → ProbabilityMeasure (ProbabilityMeasure I),
      (∀ n, (G n : Measure _).map (lawCode dyadicCode) =
        nodeLawPrior (spikeTree (normalizedWeight κ (balancedDepth n)) (dirichletLaw a))) ∧
      ∃ Q : ∀ n : ℕ, Kernel (Fin n → I) (ProbabilityMeasure I), ∃ _ : ∀ n, IsMarkovKernel (Q n),
        (∀ n, IsPosterior (G n : Measure _) (sampleIID I n) (Q n)) ∧
        ∀ α H c C : ℝ, 0 < α → 0 < c → c ≤ C → UniformSupRate (volume : Measure I) dyadicCode Q α H c C := by
  have hc := measurableEmbedding_dyadicCode
  have hi (n : ℕ) :=
      interiorSplits_spikeTree (normalizedWeight κ (balancedDepth n)) (dirichlet_interior ha)
  have hd (n : ℕ) :
      FiniteDepth (spikeTree (normalizedWeight κ (balancedDepth n)) (dirichletLaw a))
        (balancedDepth n) :=
    finiteDepth_spikeTree (fun _ => normalizedWeight_zero) _
  choose G hG using fun n => exists_node_prior_eq (μ := (volume : Measure I)) (hi n) (hd n) hc
      map_dyadicCode_eq_uniformPaths
  choose Q hQ hQ₁ using fun n => exists_node_posterior (Γ := (G n : Measure _)) (hi n) (hd n) hc.measurable hc.comap_eq.symm
    map_dyadicCode_eq_uniformPaths (hG n) n
  exact ⟨G,hG,Q,hQ,hQ₁,fun α H c C hα hc₀ hC =>
    uniformSupRate_spike_normalized ha hc.measurable hc.comap_eq.symm map_dyadicCode_eq_uniformPaths
      hα hc₀ hC hκ hG hQ₁⟩

end NonparametricBayes
