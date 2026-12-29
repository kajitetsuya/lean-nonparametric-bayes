/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.VectorGaussian

/-! # From a local comparison to expected total variation for a vector parameter
GV (2017), Theorems 12.8–9, pp. 371–376, for a vector parameter. The arguments are those of `LocalComparison`, `ExpectedNormal`, and `LocalChart`, with a norm in place of the absolute value.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.LocalAsymptoticNormality.Vector

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The error budget. -/
def cost (c L a d e κ : ℝ) :=
  2*d+4*(κ+e+(2*a/(c/8))*momentBudget E c L)

variable {S W : Measure E} {θ G : E} {s c L a d e κ r t : ℝ} {I : Information E} {A : Set E}

theorem tvDist_target_le_cost [IsProbabilityMeasure S] [IsFiniteMeasure W]
    (hc : 0 < c) (hI : I.Floor c) (hG : ‖G‖ ≤ L) (hs : 0 < s)
    (ha : 0 ≤ a) (ha' : 2*a ≤ c/8) (hd : 0 ≤ d) (hk : 0 ≤ κ)
    (hl : (target θ s I G).real Aᶜ ≤ e) (hw : Captures S W r d)
    (h : LocalBounds (target θ s I G) W A (weight θ s) a κ) :
    tvDist S (target θ s I G) ≤ cost E c L a d e κ := by
  obtain ⟨hi,hu⟩ := target_moment hc hI hG hs θ
  refine (h.tvDist_le hw (by fun_prop) (weight_nonneg _ _) hi ha
    (by positivity) ha' hd hk).trans ?_
  unfold cost
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*a/(c/8))]

/-- The bounds of a local comparison. The retained marginal may depend on the data. -/
def Certified (S : Measure E) (θ : E) (s : ℝ) (I : Information E) (G : E) (c L a d e κ : ℝ) :=
  0 < s ∧ I.Floor c ∧ ‖G‖ ≤ L ∧
    ∃ (A : Set E) (W : Measure E) (_ : IsFiniteMeasure W) (r : ℝ),
      (target θ s I G).real Aᶜ ≤ e ∧ Captures S W r d ∧
      LocalBounds (target θ s I G) W A (weight θ s) a κ

theorem Certified.tvDist_target_le_cost [IsProbabilityMeasure S]
    (h : Certified S θ s I G c L a d e κ)
    (hc : 0 < c) (ha : 0 ≤ a) (ha' : 2*a ≤ c/8) (hd : 0 ≤ d) (hk : 0 ≤ κ) :
    tvDist S (target θ s I G) ≤ cost E c L a d e κ := by
  obtain ⟨hs,hI,hG,_,_,_,_,hl,hw,h⟩ := h
  exact LocalAsymptoticNormality.Vector.tvDist_target_le_cost hc hI hG hs ha ha' hd hk hl hw h

omit [BorelSpace E] in
theorem exists_cost {c : ℝ} (hc : 0 < c) (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ 2*t ≤ c/8 ∧ cost E c L t t t t ≤ ε := by
  have h : Continuous (fun t => cost E c L t t t t) := by unfold cost;fun_prop
  have ht : Tendsto (fun t => cost E c L t t t t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [cost] using h.continuousWithinAt (s := Ioi 0) (x := 0)
      |>.tendsto
  have h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ c/16 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by positivity))
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,h₁,h₂,h₃⟩ := (hp.and
    (h₀.and (ht.eventually (ge_mem_nhds he)))).exists
  exact ⟨t,h₁,by linarith,h₃⟩

/-- A comparison of a density with the exponential of the quadratic expansion. -/
def scoreBand (θ : E) (s : ℝ) (I : Information E) (G : E) (a κ : ℝ) (A : Set E) (p : E → ℝ≥0∞) (K : ℝ) :=
  ∀ t ∈ A,
    ENNReal.ofReal (1-κ)*tilt (quadratic θ s I G t-a*weight θ s t) ≤ ENNReal.ofReal K*p t ∧
    ENNReal.ofReal K*p t ≤ tilt (quadratic θ s I G t+a*weight θ s t)

theorem scoreBand.exists_sandwich_target {p : E → ℝ≥0∞} {K a κ : ℝ} {θ G : E} {s : ℝ}
    {I : Information E} {A : Set E} (h : scoreBand θ s I G a κ A p K)
    (hs : 0 < s) (hA : MeasurableSet A) :
    ∃ C : ℝ, 0 < C ∧ LocalAsymptoticNormality.sandwich (target θ s I G)
      (ENNReal.ofReal (C*K) • (volume.restrict A).withDensity p) A (weight θ s) a κ := by
  obtain ⟨C,hC,hp⟩ := exists_target_eq_withDensity_volume hs θ I G
  refine ⟨C,hC,?_⟩
  let q := fun t => ENNReal.ofReal C*tilt (quadratic θ s I G t)
  have hq : Measurable q := by unfold q tilt; fun_prop
  let u := fun t => ENNReal.ofReal (exp (a*weight θ s t))
  let l := fun t => ENNReal.ofReal (exp (-(a*weight θ s t)))
  have hu : Measurable u := by unfold u; fun_prop
  have hl : Measurable l := by unfold l; fun_prop
  have he : ENNReal.ofReal (C*K) = ENNReal.ofReal C*ENNReal.ofReal K := ENNReal.ofReal_mul hC.le
  have hm : ENNReal.ofReal (C*K) • (volume.restrict A).withDensity p =
      (volume.restrict A).withDensity (ENNReal.ofReal (C*K) • p) :=
    (withDensity_smul' _ _ ENNReal.ofReal_ne_top).symm
  unfold LocalAsymptoticNormality.sandwich
  rw [hp,hm,← withDensity_mul _ hq (g := l) hl,← withDensity_mul _ hq (g := u) hu,
    restrict_withDensity hA,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · apply withDensity_mono
    filter_upwards [ae_restrict_mem hA] with t ht
    have hh := mul_le_mul_right (h t ht).1 (ENNReal.ofReal C)
    rw [sub_eq_add_neg (quadratic θ s I G t),tilt_add] at hh
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,he,q,l]
    simp only [tilt] at hh ⊢
    convert hh using 1 <;> ac_rfl
  refine le_trans ?_ (Measure.restrict_le_self (μ := volume.withDensity (q*u)) (s := A))
  rw [restrict_withDensity hA]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hA] with t ht
  have hh := mul_le_mul_right (h t ht).2 (ENNReal.ofReal C)
  rw [tilt_add] at hh
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,he,q,u]
  simp only [tilt] at hh ⊢
  convert hh using 1 <;> ac_rfl

/-- The marginal posterior law restricted to a set is comparable with the exponential of the quadratic expansion. -/
def Chart (S : Measure E) (θ : E) (s : ℝ) (I : Information E) (G : E) (c L t : ℝ) : Prop :=
  0 < s ∧ I.Floor c ∧ ‖G‖ ≤ L ∧
    ∃ (A : Set E) (p : E → ℝ≥0∞) (K r : ℝ), MeasurableSet A ∧
      0 < K ∧ IsFiniteMeasure ((volume.restrict A).withDensity p) ∧
      (target θ s I G).real Aᶜ ≤ t ∧
      Captures S ((volume.restrict A).withDensity p) r t ∧ scoreBand θ s I G t t A p K

theorem Chart.certified (h : Chart S θ s I G c L t) (hc : 0 < c)
    (ht : 0 ≤ t) (he : 2*t ≤ c/8) (hk : t ≤ 1) :
    Certified S θ s I G c L t t t t := by
  obtain ⟨hs,hI,hG,A,p,K,r,hA,hK,hM,hl,hw,hb⟩ := h
  obtain ⟨C,hC,hsw⟩ := hb.exists_sandwich_target hs hA
  have hf := mul_pos hC hK
  have hm := (target_moment hc hI hG hs θ).1
  have hu := integrable_exp_small (W := weight θ s) (by fun_prop)
    (weight_nonneg _ _) hm (by linarith : t ≤ c/8)
  have hd := integrable_exp_small (W := weight θ s) (by fun_prop)
    (weight_nonneg _ _) hm (by linarith : -t ≤ c/8)
  simp only [neg_mul] at hd
  have : IsFiniteMeasure (ENNReal.ofReal (C*K) • (volume.restrict A).withDensity p) :=
    ⟨by rw [smul_apply,smul_eq_mul];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  exact ⟨hs,hI,hG,A,ENNReal.ofReal (C*K) • (volume.restrict A).withDensity p,
    inferInstance,_,hl,hw.rescale hf,hsw.localBounds hk hd hu hA⟩

variable {J : Type*} {l : Filter J} {X : J → Type*} [∀ j, MeasurableSpace (X j)]
    {θ₀ : J → E} {sₙ : J → ℝ} {Iₙ : J → Information E} {Z : ∀ j, X j → E}

theorem tendsto_meanTV (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]
    (S : ∀ j, Kernel (X j) E) [∀ j, IsMarkovKernel (S j)] (hz : ∀ j, Measurable (Z j))
    (h : ∀ ε : ℝ, 0 < ε → ∃ c L : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ᶠ j in l,
      (μ j).real {x | ¬ Chart (S j x) (θ₀ j) (sₙ j) (Iₙ j) (Z j x) c L t} ≤ ε) :
    Tendsto (fun j => meanTV (μ j) (S j) (comparison (θ₀ j) (sₙ j) (Iₙ j) (hz j))) l (𝓝 0) := by
  refine LocalAsymptoticNormality.tendsto_meanTV μ S _ ?_
  intro ε he
  obtain ⟨c,L,hc,hu⟩ := h ε he
  obtain ⟨t,ht,ht',hb⟩ := exists_cost (E := E) hc L he
  let a := min t 1
  have ha : 0 < a := lt_min ht one_pos
  have ha' : a ≤ t := min_le_left _ _
  have h₀ : cost E c L a a a a ≤ cost E c L t t t t := by
    unfold cost
    have := budget_nonneg (E := E) c L
    gcongr
  filter_upwards [hu a ha] with j hj
  refine ⟨{x | Chart (S j x) (θ₀ j) (sₙ j) (Iₙ j) (Z j x) c L a},hj,?_⟩
  intro x hx
  have hh : 2*a ≤ c/8 := by linarith
  have hs := Chart.certified hx hc ha.le hh (min_le_right _ _)
  exact (hs.tvDist_target_le_cost hc ha.le hh ha.le ha.le).trans (h₀.trans hb)

end NonparametricBayes.LocalAsymptoticNormality.Vector
end
