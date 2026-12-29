/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.DirichletAverages
import NonparametricBayes.SpeciesSampling.CutIntegrals
import NonparametricBayes.SpeciesSampling.DistinctIntegrals
import NonparametricBayes.SpeciesSampling.PitmanYorConsistency

/-! # The Pitman–Yor posterior as an array of independent terms
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. The conditions of the limit theorem for averages with Dirichlet weights are derived from limits of averages along one data sequence. The averages are those of the functions, of their products, and of the large values of the squared envelope. The true law can have a discrete part and a part without atoms.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture BridgeLimit

variable {S : Type*} [MeasurableSpace S] (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] (ω : ℕ → S)

/-- The number of terms. -/
abbrev size (ω : ℕ → S) (n : ℕ) : ℕ := n+distinctCount (prefixSample n ω)

/-- The parameters of the weights. -/
def shapes (n : ℕ) (i : Fin (size ω n)) : ℝ≥0 := cellShape s (prefixSample n ω) (finSumFinEquiv.symm i)

/-- The laws of the random measures. -/
def laws (n : ℕ) (i : Fin (size ω n)) : Measure (ProbabilityMeasure S) := cellLaws s G (prefixSample n ω) (finSumFinEquiv.symm i)

instance (n : ℕ) (i : Fin (size ω n)) : IsProbabilityMeasure (laws s G ω n i) := inferInstanceAs (IsProbabilityMeasure (cellLaws s G _ _))

theorem sum_cells (q : ℝ≥0 → Measure (ProbabilityMeasure S) → ℝ) (n : ℕ) : ∑ i, q (shapes s ω n i) (laws s G ω n i) =
    ∑ i : Fin n, q (observationShape s (prefixSample n ω) i) (Measure.dirac (pointMass (ω i)))+∑ k : Fin (distinctCount (prefixSample n ω)), q (processShape s k) (processLaw s G k) := by
  have h := Equiv.sum_comp finSumFinEquiv.symm fun i => q (cellShape s (prefixSample n ω) i) (cellLaws s G (prefixSample n ω) i)
  exact h.trans (Fintype.sum_sum_type _)

/-- The average of a function over the observations, with a correction for the different observations. -/
def pointAverage (g : S → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, g (ω i)-s.discount*distinctSum g ω n)/n

/-- The limit of the average. -/
def pointMean (P₀ : Measure S) (g : S → ℝ) : ℝ := ∫ x, g x ∂P₀-s.discount*∫ x, g x ∂diffusePart P₀

omit [MeasurableSpace S] in
theorem sum_points (g : S → ℝ) (n : ℕ) : (∑ i : Fin n, (observationShape s (prefixSample n ω) i : ℝ)*g (ω i))/n = pointAverage s ω g n := by
  have h := observationShape_sum s (prefixSample n ω) g
  rw [sum_distinct] at h
  unfold pointAverage
  rw [Finset.sum_range]
  exact congrArg (·/(n : ℝ)) h

/-- The sum of a term for the first process and a term for every other process. -/
theorem tendsto_block {K : ℕ → ℕ} {ξ : ℝ} (hK : ∀ n, 0 < n → 0 < K n)
    (h : Tendsto (fun n => (K n : ℝ)/n) atTop (𝓝 ξ)) (c₀ c₁ : ℝ) :
    Tendsto (fun n : ℕ => (∑ k : Fin (K n), if (k : ℕ) = 0 then c₀ else c₁)/(n : ℝ)) atTop (𝓝 (ξ*c₁)) := by
  have h₁ : Tendsto (fun n : ℕ => (c₀-c₁)/(n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h₂ := (h.mul_const c₁).add h₁
  rw [add_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k,hk⟩ : ∃ k, K n = k+1 := ⟨K n-1,by have := hK n hn; omega⟩
  have h₃ : ∑ j : Fin (K n), (if (j : ℕ) = 0 then c₀ else c₁) = c₀+k*c₁ := by
    rw [hk,Fin.sum_univ_succ]
    simp
  rw [h₃,hk]
  push_cast
  ring

/-- The parameter of the first process and the parameter of the other processes. -/
theorem process_term_eq (q : ℝ≥0 → Measure (ProbabilityMeasure S) → ℝ) {K : ℕ} (k : Fin K) :
    q (processShape s k) (processLaw s G k) =
    if (k : ℕ) = 0 then q (s.concentration+s.discount).toNNReal ((withConcentration s (s.concentration+s.discount)).law G) else q s.discount.toNNReal ((withConcentration s s.discount).law G) := by
  unfold processShape processLaw
  split_ifs <;> rfl

/-- The limit of the average of a term over the array. -/
theorem tendsto_array (q : ℝ≥0 → Measure (ProbabilityMeasure S) → ℝ) {g : S → ℝ} {c ξ : ℝ}
    (hq : ∀ (b : ℝ≥0) (y : S), q b (Measure.dirac (pointMass y)) = b*g y)
    (hp : Tendsto (pointAverage s ω g) atTop (𝓝 c)) (hK : Tendsto (fun n => distinctSum (fun _ => (1 : ℝ)) ω n/n) atTop (𝓝 ξ)) :
    Tendsto (fun n : ℕ => (∑ i, q (shapes s ω n i) (laws s G ω n i))/(n : ℝ)) atTop (𝓝 (c+ξ*q s.discount.toNNReal ((withConcentration s s.discount).law G))) := by
  have h₁ (n : ℕ) : distinctSum (fun _ => (1 : ℝ)) ω n = distinctCount (prefixSample n ω) := by
    rw [← sum_distinct]
    simp
  simp only [h₁] at hK
  have h₂ :=
      hp.add (tendsto_block (fun n hn => distinctCount_pos hn _) hK
        (q (s.concentration+s.discount).toNNReal
          ((withConcentration s (s.concentration+s.discount)).law G))
            (q s.discount.toNNReal ((withConcentration s s.discount).law G)))
  refine h₂.congr fun n => ?_
  rw [sum_cells,add_div]
  simp only [hq,sum_points,process_term_eq]

theorem tendsto_integral_excess {X : Type*} [MeasurableSpace X] {μ : Measure X} {h : X → ℝ}
    (h₂ : MemLp h 2 μ) : Tendsto (fun R : ℕ => ∫ x, excess R (h x) ∂μ) atTop (𝓝 0) := by
  have h₃ := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun R : ℕ => fun x => excess R (h x)) (f := fun _ => 0) (fun x => h x^2) (fun R => (GammaMoments.integrable_tail h₂ R).aestronglyMeasurable) h₂.integrable_sq
    (fun R => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · simpa using h₃
  · rw [Real.norm_eq_abs,abs_of_nonneg (excess_nonneg _ _)]
    exact indicator_le_self' (fun _ _ => sq_nonneg _) _
  · obtain ⟨N,hN⟩ := exists_nat_ge (h x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with R hR
    have h₄ : h x ≤ R := hN.trans (by exact_mod_cast hR)
    exact (indicator_of_notMem (s := {y : ℝ | (R : ℝ) < y}) (not_lt.mpr h₄) _).symm

variable {T : Type*} {f : T → S → ℝ} {F : S → ℝ}

/-- The limit of the averaged second moments. -/
def secondLimit (P₀ : Measure S) (ξ : ℝ) (g h : S → ℝ) : ℝ := pointMean s P₀ (fun x => g x*h x)+ξ*(s.discount*(1-s.discount)*(∫ x, g x*h x ∂G)+s.discount^2*((∫ x, g x ∂G)*∫ x, h x ∂G))

/-- The limit of the mean. -/
def firstLimit (P₀ : Measure S) (ξ : ℝ) (g : S → ℝ) : ℝ := pointMean s P₀ g+ξ*(s.discount*∫ x, g x ∂G)

/-- Conditions on the class of functions. -/
structure Envelope (F : S → ℝ) (f : T → S → ℝ) (G : Measure S) : Prop where
  measurable : ∀ t, Measurable (f t)
  envelope_measurable : Measurable F
  bound : ∀ t x, abs (f t x) ≤ F x
  nonneg : ∀ x, 0 ≤ F x
  square : MemLp F 2 G

/-- Limits of averages along one data sequence. The field `square` is a condition on the true law, and `count` says that the number of different observations divided by the sample size has the limit `ξ`. -/
structure GoodPath (F : S → ℝ) (f : T → S → ℝ) (P₀ : Measure S) (ω : ℕ → S) (ξ : ℝ) : Prop where
  square : MemLp F 2 P₀
  count : Tendsto (fun n => distinctSum (fun _ => (1 : ℝ)) ω n/n) atTop (𝓝 ξ)
  mean : ∀ t, Tendsto (pointAverage s ω (f t)) atTop (𝓝 (pointMean s P₀ (f t)))
  second : ∀ t u, Tendsto (pointAverage s ω fun x => f t x*f u x) atTop (𝓝 (pointMean s P₀ fun x => f t x*f u x))
  tail : ∀ R : ℕ, Tendsto (pointAverage s ω fun x => excess R (F x)) atTop (𝓝 (pointMean s P₀ fun x => excess R (F x)))

variable {s G ω}

omit [IsProbabilityMeasure G] in
theorem Envelope.memLp (h : Envelope F f G) (t : T) : MemLp (f t) 2 G := h.square.of_le (h.measurable t).aestronglyMeasurable (ae_of_all _ fun x => by
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (h.bound t x).trans (le_abs_self _))

theorem integral_dirac_pointMass_eq (hF : Measurable F) {g : S → ℝ} (hg : Measurable g) {u : ℝ → ℝ}
    (hu : Measurable u) (y : S) : ∫ P, u (cutMean F g P) ∂Measure.dirac (pointMass y) =
      u (g y) := by
  refine (integral_dirac' (fun P => u (cutMean F g P)) _ (hu.comp (measurable_cutMean hF hg)).stronglyMeasurable).trans ?_
  rw [cutMean_eq hF hg]

theorem Envelope.process_mean_eq (h : Envelope F f G) (r : StickParameters) (t : T) : ∫ P,
    cutMean F (f t) P ∂r.law G = ∫ x, f t x ∂G :=
  (integral_congr_ae (cutMean_ae (process_integrable r G (h.square.integrable one_le_two)) _)).trans
      (SpeciesSampling.process_mean_eq r G ((h.memLp t).integrable one_le_two))

theorem Envelope.process_second_eq (h : Envelope F f G) (r : StickParameters) (t u : T) : ∫ P,
    cutMean F (f t) P*cutMean F (f u) P ∂r.law G =
    (1-r.discount)/(r.concentration+1)*∫ x, f t x*f u x ∂G+(r.concentration+r.discount)/(r.concentration+1)*((∫ x, f t x ∂G)*∫ x, f u x ∂G) := by
  have h₁ := process_integrable r G (h.square.integrable one_le_two)
  exact (integral_congr_ae ((cutMean_ae h₁ _).mul (cutMean_ae h₁ _))).trans
      (process_cross_eq r G (h.measurable t) (h.memLp t) (h.measurable u) (h.memLp u))

theorem Envelope.memLp_cutMean (h : Envelope F f G) (r : StickParameters) :
    MemLp (cutMean F F) 2 (r.law G) :=
  (memLp_congr_ae (cutMean_ae (process_integrable r G (h.square.integrable one_le_two)) _)).mpr (process_memLp r G h.envelope_measurable h.square)

theorem law_cases {p : Measure (ProbabilityMeasure S) → Prop} (h₁ : ∀ y, p (Measure.dirac (pointMass y))) (h₂ : ∀ r : StickParameters, p (r.law G)) (n : ℕ) (i : Fin (size ω n)) : p (laws s G ω n i) := by
  unfold laws
  rcases finSumFinEquiv.symm i with j | k
  · exact h₁ _
  · change p (processLaw s G k)
    unfold processLaw
    split_ifs
    · exact h₂ _
    · exact h₂ _

omit [MeasurableSpace S] in
theorem shapes_le (n : ℕ) (i : Fin (size ω n)) : (shapes s ω n i : ℝ) ≤ 1+(s.concentration+s.discount) := by
  have h₀ := s.lower
  have h₁ := s.range
  unfold shapes
  rcases finSumFinEquiv.symm i with j | k
  · change (observationShape s _ j : ℝ) ≤ _
    rw [observationShape_coe]
    split_ifs <;> linarith [h₁.1]
  · change (processShape s k : ℝ) ≤ _
    by_cases hk : (k : ℕ) = 0
    · rw [processShape_zero s hk]
      linarith
    · rw [processShape_eq_discount s hk]
      linarith [h₁.2]

omit [IsProbabilityMeasure G] in
theorem memLp_cutMean (h : Envelope F f G) (y : S) :
    MemLp (cutMean F F) 2 (Measure.dirac (pointMass y)) := by
  have h₁ := measurable_cutMean h.envelope_measurable h.envelope_measurable
  exact (memLp_two_iff_integrable_sq h₁.aestronglyMeasurable).mpr (integrable_dirac' (h₁.pow_const 2).stronglyMeasurable (by finiteness))

/-- The conditions of the limit theorem hold along a good data sequence. -/
theorem GoodPath.conditions {P₀ : Measure S} {ξ : ℝ} (hf : Envelope F f G) (h : GoodPath s F f P₀ ω ξ) :
    Conditions (shapes s ω) (laws s G ω) (fun P t => cutMean F (f t) P) (cutMean F F) (1+(s.concentration+s.discount)) (fun t u => secondLimit s G P₀ ξ (f t) (f u)) (fun t => firstLimit s G P₀ ξ (f t)) where
  measurable t := measurable_cutMean hf.envelope_measurable (hf.measurable t)
  envelope_measurable := measurable_cutMean hf.envelope_measurable hf.envelope_measurable
  envelope_nonneg := cutMean_nonneg hf.nonneg
  envelope P t := abs_cutMean_le (hf.bound t) P
  square n i :=
      law_cases (p := fun ρ => MemLp (cutMean F F) 2 ρ) (memLp_cutMean hf)
        (fun r => hf.memLp_cutMean r) n i
  bounded := shapes_le
  total := by
    have h₁ : Tendsto (fun n : ℕ => s.concentration/(n : ℝ)+1) atTop (𝓝 (0+1)) := (tendsto_const_div_atTop_nhds_zero_nat _).add_const 1
    rw [zero_add] at h₁
    refine h₁.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h₂ := cellShape_sum s hn (prefixSample n ω)
    rw [NNReal.coe_sum] at h₂
    have h₃ : ∑ i, (shapes s ω n i : ℝ) = s.concentration+n := (Equiv.sum_comp finSumFinEquiv.symm fun i => (cellShape s (prefixSample n ω) i : ℝ)).trans h₂
    rw [h₃,add_div,div_self hn']
  tail ε hε := by
    let Q := (withConcentration s s.discount).law G
    let b : ℝ := s.discount.toNNReal
    have h₁ :=
        (tendsto_integral_excess h.square).add
          ((tendsto_integral_excess (hf.memLp_cutMean (withConcentration s s.discount))).const_mul
            (ξ*b))
    rw [mul_zero,add_zero] at h₁
    obtain ⟨R,h₂,hR⟩ := ((h₁.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
    refine ⟨R,by exact_mod_cast hR,?_⟩
    have hu : Measurable (excess R) := (measurable_id.pow_const 2).indicator measurableSet_Ioi
    have h₃ :=
        tendsto_array s G ω (fun b ρ => (b : ℝ)*∫ P, excess R (cutMean F F P) ∂ρ)
          (g := fun x => excess R (F x))
            (fun b y => by rw [integral_dirac_pointMass_eq hf.envelope_measurable
              hf.envelope_measurable hu]) (h.tail R) h.count
    refine (h₃.eventually (gt_mem_nhds ?_)).mono fun n hn => hn.le
    refine lt_of_le_of_lt ?_ h₂
    have h₄ : pointMean s P₀ (fun x => excess R (F x)) ≤ ∫ x, excess R (F x) ∂P₀ := sub_le_self _ (mul_nonneg s.range.1 (integral_nonneg fun x => excess_nonneg _ _))
    rw [← mul_assoc]
    exact add_le_add_left h₄ _
  mean t := by
    have h₁ :=
        tendsto_array s G ω (fun b ρ => (b : ℝ)*∫ P, cutMean F (f t) P ∂ρ) (g := f t)
          (fun b y => by rw [integral_dirac_pointMass_eq hf.envelope_measurable (hf.measurable t)
            (u := fun x => x) measurable_id]) (h.mean t) h.count
    rwa [hf.process_mean_eq,Real.coe_toNNReal _ s.range.1] at h₁
  second t u := by
    let q (b : ℝ≥0) (ρ : Measure (ProbabilityMeasure S)) : ℝ := (b : ℝ)*(1+(b : ℝ))*(∫ P, cutMean F (f t) P*cutMean F (f u) P ∂ρ)-(b : ℝ)^2*((∫ P, cutMean F (f t) P ∂ρ)*(∫ P, cutMean F (f u) P ∂ρ))
    have hm (t : T) := measurable_cutMean hf.envelope_measurable (hf.measurable t)
    have h₁ :=
        tendsto_array s G ω q (g := fun x => f t x*f u x) (fun b y => ?_) (h.second t u) h.count
    · have h₂ : q s.discount.toNNReal ((withConcentration s s.discount).law G) = s.discount*(1-s.discount)*(∫ x, f t x*f u x ∂G)+s.discount^2*((∫ x, f t x ∂G)*∫ x, f u x ∂G) := by
        unfold q
        rw [hf.process_second_eq,hf.process_mean_eq,hf.process_mean_eq,
            Real.coe_toNNReal _ s.range.1]
        rcases s.range.1.eq_or_lt with h₀ | h₀
        · rw [← h₀]
          ring
        · rw [concentration_eq_of_pos s h₀]
          change s.discount*(1+s.discount)*((1-s.discount)/(s.discount+1)*_+(s.discount+s.discount)/(s.discount+1)*_)-_ = _
          field_simp
          ring
      rw [h₂] at h₁
      exact h₁
    · unfold q
      have h₂ : ∫ P, cutMean F (f t) P*cutMean F (f u) P ∂Measure.dirac (pointMass y) = cutMean F (f t) (pointMass y)*cutMean F (f u) (pointMass y) :=
        integral_dirac' (fun P => cutMean F (f t) P*cutMean F (f u) P) _ ((hm t).mul (hm u)).stronglyMeasurable
      rw [h₂,integral_dirac' _ _ (hm t).stronglyMeasurable,
          integral_dirac' _ _ (hm u).stronglyMeasurable,cutMean_eq hf.envelope_measurable
            (hf.measurable t),cutMean_eq hf.envelope_measurable (hf.measurable u)]
      ring

end NonparametricBayes.PosteriorArray
end
