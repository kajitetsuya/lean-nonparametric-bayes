/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.UniformPaths

/-! # The Bernstein–von Mises theorem for the Pitman–Yor posterior over Donsker classes
GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. The class is a Donsker class for the true law, and the integrals of the class form a Donsker class for the Pitman–Yor law with concentration equal to the discount. The second condition is not used when the discount is zero. The envelope is square integrable under the true law and under the base measure. The limit holds for almost every data sequence, in the space of bounded functions, with outer expectations.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture BridgeLimit EmpiricalProcess.CubeRoot

theorem mul_excess_le {R a h : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hh : abs h ≤ 2*a) : a*abs h ≤ R*abs h+2*excess R a := by
  unfold excess
  by_cases h₁ : R < a
  · rw [indicator_of_mem (s := {x : ℝ | R < x}) h₁]
    nlinarith [abs_nonneg h,mul_nonneg hR (abs_nonneg h)]
  · rw [indicator_of_notMem (s := {x : ℝ | R < x}) h₁,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_right (not_lt.mp h₁) (abs_nonneg h)

theorem product_gap_le {R a x y x' y' : ℝ} (hR : 0 ≤ R) (hx : abs x ≤ a) (hy : abs y ≤ a)
    (hx' : abs x' ≤ a) (hy' : abs y' ≤ a) :
    abs (x*y-x'*y') ≤ R*(abs (x-x')+abs (y-y'))+4*excess R a := by
  have ha : 0 ≤ a := (abs_nonneg x).trans hx
  have h₁ := mul_excess_le hR ha ((abs_sub x x').trans (by linarith : _ ≤ 2*a))
  have h₂ := mul_excess_le hR ha ((abs_sub y y').trans (by linarith : _ ≤ 2*a))
  have h₃ : x*y-x'*y' = x*(y-y')+y'*(x-x') := by ring
  rw [h₃]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₄ := mul_le_mul_of_nonneg_right hx (abs_nonneg (y-y'))
  have h₅ := mul_le_mul_of_nonneg_right hy' (abs_nonneg (x-x'))
  linarith

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {ω : ℕ → S} {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S} [IsProbabilityMeasure P₀]

omit hG [IsProbabilityMeasure P₀] in
theorem Envelope.true_memLp (hf : Envelope F f G) (hF : MemLp F 2 P₀) (t : T) : MemLp (f t) 2 P₀ := hF.of_le (hf.measurable t).aestronglyMeasurable (ae_of_all _ fun x => by
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (hf.bound t x).trans (le_abs_self _))

omit hG in
/-- A good data sequence for a dense part of the class is good for the class. -/
theorem GoodPath.extend [MeasurableSingletonClass S] {ξ : ℝ} {D : Set T} (hf : Envelope F f G) (hu : UniformPath P₀ f ω) (hD : ∀ t, ∀ η : ℝ, 0 < η → ∃ d ∈ D, pointGap P₀ f t d < η)
    (h : GoodPath s F (fun d : D => f d) P₀ ω ξ) : GoodPath s F f P₀ ω ξ := by
  have hl := hf.true_memLp h.square
  have hi (t : T) := (hl t).integrable one_le_two
  have hg {t d : T} {η : ℝ} (hη : pointGap P₀ f t d < η) : ∫ x, abs (f t x-f d x) ∂P₀ ≤ η := (mean_le_gap (hl t) (hl d)).trans hη.le
  refine ⟨h.square,h.count,fun t => ?_,fun t u => ?_,h.tail⟩
  · refine tendsto_pointAverage (hi t) fun ε hε => ?_
    obtain ⟨d,hd,h₁⟩ := hD t (ε/2) (half_pos hε)
    refine ⟨f d,hi d,h.mean ⟨d,hd⟩,?_,(hg h₁).trans (half_le_self hε.le)⟩
    filter_upwards [hu.average (ε/2) (half_pos hε)] with n hn
    exact (hn t d).trans ((add_le_add (hg h₁) le_rfl).trans_eq (add_halves ε))
  · refine tendsto_pointAverage ((hl t).integrable_mul (hl u)) fun ε hε => ?_
    have hσ : 0 < 1-s.discount := sub_pos.mpr s.range.2
    let κ := ε*(1-s.discount)/16
    have hκ : 0 < κ := by positivity
    have hκ' : κ ≤ ε/16 := by
      unfold κ
      have := mul_le_of_le_one_right hε.le (show 1-s.discount ≤ 1 by linarith [s.range.1])
      linarith
    obtain ⟨R,hR⟩ := ((tendsto_integral_excess h.square).eventually (gt_mem_nhds hκ)).exists
    let η := ε/(8*((R : ℝ)+1))
    have hη : 0 < η := by positivity
    have hRη : (R : ℝ)*(4*η) ≤ ε/2 := by
      have : (R : ℝ)*(4*η) = ε/2*(R/(R+1)) := by unfold η; field_simp; ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    obtain ⟨d,hd,h₁⟩ := hD t η hη
    obtain ⟨e,he,h₂⟩ := hD u η hη
    have h₃ (x : S) :=
        product_gap_le (R := R) (Nat.cast_nonneg R) (hf.bound t x) (hf.bound u x) (hf.bound d x)
          (hf.bound e x)
    have hx := GammaMoments.integrable_tail h.square (R : ℝ)
    have hx₀ (x : S) : 0 ≤ excess (R : ℝ) (F x) := excess_nonneg _ _
    refine ⟨fun x => f d x*f e x,(hl d).integrable_mul (hl e),h.second ⟨d,hd⟩ ⟨e,he⟩,?_,?_⟩
    · have h₄ : pointMean s P₀ (fun x => excess (R : ℝ) (F x)) < κ := lt_of_le_of_lt ((le_abs_self _).trans ((abs_pointMean_le hx).trans_eq (integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (hx₀ x))))) hR
      filter_upwards [hu.average η hη,(h.tail R).eventually (gt_mem_nhds h₄)] with n h₅ h₆
      have h₇ : (∑ i ∈ Finset.range n, excess (R : ℝ) (F (ω i)))/n ≤ ε/16 := by
        have := (average_le_pointAverage (s := s) (ω := ω) hx₀ n).trans h₆.le
        have h₈ : κ = (1-s.discount)*(ε/16) := by unfold κ; ring
        rw [h₈] at this
        exact le_of_mul_le_mul_left this hσ
      have h₈ : (∑ i ∈ Finset.range n, abs (f t (ω i)*f u (ω i)-f d (ω i)*f e (ω i)))/n ≤
          R*((∑ i ∈ Finset.range n, abs (f t (ω i)-f d (ω i)))/n+(∑ i ∈ Finset.range n, abs (f u (ω i)-f e (ω i)))/n)+4*((∑ i ∈ Finset.range n, excess (R : ℝ) (F (ω i)))/n) := by
        refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h₃ (ω i)) (Nat.cast_nonneg n)).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
        ring
      refine h₈.trans ?_
      have h₉ := mul_le_mul_of_nonneg_left (add_le_add ((h₅ t d).trans (add_le_add (hg h₁) le_rfl)) ((h₅ u e).trans (add_le_add (hg h₂) le_rfl))) (Nat.cast_nonneg (α := ℝ) R)
      linarith
    · have h₄ : Integrable (fun x => R*(abs (f t x-f d x)+abs (f u x-f e x))+4*excess (R : ℝ) (F x)) P₀ := ((((hi t).sub (hi d)).abs.add ((hi u).sub (hi e)).abs).const_mul _).add (hx.const_mul 4)
      refine (integral_mono (((hl t).integrable_mul (hl u)).sub ((hl d).integrable_mul (hl e))).abs h₄ h₃).trans ?_
      have h₅ : ∫ x, (R*(abs (f t x-f d x)+abs (f u x-f e x))+4*excess (R : ℝ) (F x)) ∂P₀ = R*(∫ x, abs (f t x-f d x) ∂P₀+∫ x, abs (f u x-f e x) ∂P₀)+4*∫ x, excess (R : ℝ) (F x) ∂P₀ := by
        have j₁ : Integrable (fun x => abs (f t x-f d x)) P₀ := ((hi t).sub (hi d)).abs
        have j₂ : Integrable (fun x => abs (f u x-f e x)) P₀ := ((hi u).sub (hi e)).abs
        have j₃ : Integrable (fun x => (R : ℝ)*(abs (f t x-f d x)+abs (f u x-f e x))) P₀ := (j₁.add j₂).const_mul _
        have j₄ : Integrable (fun x => 4*excess (R : ℝ) (F x)) P₀ := hx.const_mul 4
        rw [integral_add j₃ j₄,integral_const_mul,integral_const_mul,integral_add j₁ j₂]
      rw [h₅]
      have h₉ := mul_le_mul_of_nonneg_left (add_le_add (hg h₁) (hg h₂)) (Nat.cast_nonneg (α := ℝ) R)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hη.le]

/-- A Donsker class is totally bounded. -/
theorem donsker_totallyBounded {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {g : T → X → ℝ} (hl : ∀ t, MemLp (g t) 2 μ) (hd : IsDonskerL2 μ (range g)) : TotallyBounded (range fun t => (hl t).toLp) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN,h⟩ := hd.2.1 ε hε
  choose k hk using fun v : N => hN v.2
  refine ⟨range fun v => (hl (k v)).toLp,finite_range _,?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨v,hv,h₁⟩ := h (g t) ⟨t,rfl⟩
  refine mem_iUnion₂.mpr ⟨_,⟨⟨v,hv⟩,rfl⟩,?_⟩
  rw [Metric.mem_ball,dist_edist,Lp.edist_toLp_toLp,hk ⟨v,hv⟩]
  exact (ENNReal.toReal_lt_toReal (h₁.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr h₁ |>.trans_eq (ENNReal.toReal_ofReal hε.le)

theorem totallyBounded_product {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {A : Set X} {B : Set Y} (hA : TotallyBounded A) (hB : TotallyBounded B) : TotallyBounded (A ×ˢ B) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨M,hM,h₁⟩ := Metric.totallyBounded_iff.mp hA ε hε
  obtain ⟨N,hN,h₂⟩ := Metric.totallyBounded_iff.mp hB ε hε
  refine ⟨M ×ˢ N,hM.prod hN,fun z hz => ?_⟩
  obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp (h₁ hz.1)
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (h₂ hz.2)
  refine mem_iUnion₂.mpr ⟨(x,y),⟨hx,hy⟩,?_⟩
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt hx' hy'

/-- The class as a part of a product of two spaces of square integrable functions. -/
def place (hf : Envelope F f G) (hF : MemLp F 2 P₀) (s : StickParameters) (t : T) : Lp ℝ 2 P₀ × Lp ℝ 2 (baseLaw s G) :=
  ((hf.true_memLp hF t).toLp,√s.discount • (hf.process_memLp (withConcentration s s.discount) t).toLp)

omit [IsProbabilityMeasure P₀] in
theorem place_close (hf : Envelope F f G) (hF : MemLp F 2 P₀) {δ : ℝ} {t u : T} (h : dist (place hf hF s t) (place hf hF s u) < δ) : Close s G P₀ F f δ t u := by
  rw [Prod.dist_eq] at h
  refine ⟨?_,?_⟩
  · have h₁ := (le_max_left _ _).trans_lt h
    unfold place at h₁
    rwa [dist_edist,Lp.edist_toLp_toLp] at h₁
  · have h₁ := (le_max_right _ _).trans_lt h
    unfold place at h₁
    rw [dist_smul₀,Real.norm_of_nonneg (Real.sqrt_nonneg _),dist_edist,Lp.edist_toLp_toLp] at h₁
    exact h₁

theorem place_totallyBounded (hf : Envelope F f G) (hF : MemLp F 2 P₀) (hd : IsDonskerL2 P₀ (range f)) (hQ : ProcessDonsker s G F f) : TotallyBounded (range (place hf hF s)) := by
  have h₁ := donsker_totallyBounded (hf.true_memLp hF) hd
  have h₂ : TotallyBounded (range fun t => √s.discount • (hf.process_memLp (withConcentration s s.discount) t).toLp) := by
    rcases s.range.1.eq_or_lt with h₀ | h₀
    · refine (finite_singleton (0 : Lp ℝ 2 (baseLaw s G))).totallyBounded.subset ?_
      rintro _ ⟨t,rfl⟩
      have h₃ : √s.discount = 0 := by rw [← h₀,Real.sqrt_zero]
      beta_reduce
      rw [h₃]
      exact zero_smul _ _
    · have h₃ := (donsker_totallyBounded (hf.process_memLp (withConcentration s s.discount)) (hQ h₀)).image (uniformContinuous_const_smul √s.discount)
      rwa [← range_comp] at h₃
  exact (totallyBounded_product h₁ h₂).subset (by rintro _ ⟨t,rfl⟩; exact ⟨⟨t,rfl⟩,⟨t,rfl⟩⟩)

/-- The limit along one data sequence. -/
theorem GoodPath.donsker_limit [StandardBorelSpace S] [Nonempty T] {ξ : ℝ} (hf : Envelope F f G) (h : GoodPath s F f P₀ ω ξ) (hu : UniformPath P₀ f ω) (hd : IsDonskerL2 P₀ (range f)) (hQ : ProcessDonsker s G F f) :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => limitCovariance s G P₀ ξ (f (c j)) (f (c l)))) ∧
      WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (posteriorProcess s G F f ω) atTop W := by
  let := PseudoMetricSpace.induced (place hf h.square s) inferInstance
  have hc := h.conditions hf
  have hT : TotallyBounded (univ : Set T) := by
    have h₁ : IsUniformInducing (place hf h.square s) := ⟨rfl⟩
    rw [← totallyBounded_image_iff h₁,image_univ]
    exact place_totallyBounded hf h.square hd hQ
  obtain ⟨W,h₁,h₂,h₃,h₄⟩ := hc.exists_process hT fun ε η hε hη => by
    obtain ⟨δ,hδ,h₅⟩ := hu.exists_eventually_measure_rowLaw_le hf h.square hQ hε (half_pos hη)
    refine ⟨δ,hδ,?_⟩
    refine lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) (h₅.mono fun n hn => (measure_mono ?_).trans hn)) ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη))
    rintro x ⟨t,u,h₆,h₇⟩
    rw [toLInf_apply (hc.bddAbove_range_norm_scaledSum n x),
        toLInf_apply (hc.bddAbove_range_norm_scaledSum n x)] at h₇
    exact ⟨t,u,place_close hf h.square h₆,h₇⟩
  exact ⟨W,h₁,h₂,h₃,weakConv_speciesPosterior_prefixSample hf h₄⟩

omit hG in
/-- Almost every data sequence is good for a Donsker class. -/
theorem donskerPath_ae [StandardBorelSpace S] (s : StickParameters) (hf : Envelope F f G) (hF : MemLp F 2 P₀) (hd : IsDonskerL2 P₀ (range f)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), GoodPath s F f P₀ ω ((diffusePart P₀).real univ) ∧ UniformPath P₀ f ω := by
  have h₁ (k : ℕ) : ∃ N : Set T, N.Finite ∧ ∀ t, ∃ d ∈ N, pointGap P₀ f t d < 1/((k : ℝ)+1) := by
    obtain ⟨N,hN,h⟩ := hd.2.1 (1/((k : ℝ)+1)) (by positivity)
    choose c hc using fun v : N => hN v.2
    refine ⟨range c,finite_range c,fun t => ?_⟩
    obtain ⟨v,hv,h₂⟩ := h (f t) ⟨t,rfl⟩
    refine ⟨_,⟨⟨v,hv⟩,rfl⟩,?_⟩
    unfold pointGap
    rw [hc ⟨v,hv⟩]
    exact (ENNReal.toReal_lt_toReal (h₂.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr h₂ |>.trans_eq (ENNReal.toReal_ofReal (by positivity))
  choose N hN h₂ using h₁
  let D := ⋃ k, N k
  have hD : D.Countable := countable_iUnion fun k => (hN k).countable
  have := hD.to_subtype
  have hf' : Envelope F (fun d : D => f d) G := ⟨fun d => hf.measurable d,hf.envelope_measurable,fun d => hf.bound d,hf.nonneg,hf.square⟩
  filter_upwards [goodPath_ae P₀ s hf' hF,uniformPath_ae hd hf.measurable hf.envelope_measurable hF hf.bound] with ω h₃ h₄
  refine ⟨h₃.extend hf h₄ fun t η hη => ?_,h₄⟩
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hη
  obtain ⟨d,hd₁,hd₂⟩ := h₂ k t
  exact ⟨d,mem_iUnion.mpr ⟨k,hd₁⟩,hd₂.trans hk⟩

/-- The Bernstein–von Mises theorem for a Donsker class, for almost every data sequence. -/
theorem bernstein_vonMises [StandardBorelSpace S] [Nonempty T] (P₀ : Measure S) [IsProbabilityMeasure P₀] (s : StickParameters) (hf : Envelope F f G) (hF : MemLp F 2 P₀) (hd : IsDonsker P₀ (range f))
    (hQ : 0 < s.discount → IsDonsker (baseLaw s G) (range fun t => cutMean F (f t))) :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => limitCovariance s G P₀ ((diffusePart P₀).real univ) (f (c j)) (f (c l)))) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (bridgeProcess s G f ω) atTop W := by
  have hd' : IsDonskerL2 P₀ (range f) := hd.isDonskerL2 (M := ∫ x, F x ∂P₀) (by rintro _ ⟨t,rfl⟩; exact hf.measurable t) (by rintro _ ⟨t,rfl⟩; exact hf.true_memLp hF t)
    (by rintro _ ⟨t,rfl⟩; exact norm_integral_le_of_norm_le (f := f t) (hF.integrable one_le_two) (ae_of_all _ (hf.bound t)))
  have hQ' : ProcessDonsker s G F f := fun h₀ => (hQ h₀).isDonskerL2 (M := ∫ P, cutMean F F P ∂baseLaw s G) (by rintro _ ⟨t,rfl⟩; exact measurable_cutMean hf.envelope_measurable (hf.measurable t)) (by rintro _ ⟨t,rfl⟩; exact hf.process_memLp _ t)
    (by rintro _ ⟨t,rfl⟩; exact norm_integral_le_of_norm_le (f := cutMean F (f t))
          ((hf.memLp_cutMean _).integrable one_le_two)
            (ae_of_all _ fun P => abs_cutMean_le (hf.bound t) P))
  have h₁ := donskerPath_ae s hf hF hd'
  obtain ⟨ω₀,h₀,hu₀⟩ := h₁.exists
  obtain ⟨W,hW,hK,hm,-⟩ := h₀.donsker_limit hf hu₀ hd' hQ'
  refine ⟨W,hW,hK,hm,h₁.mono fun ω h => ?_⟩
  obtain ⟨W',hW',hK',hm',hc⟩ := h.1.donsker_limit hf h.2 hd' hQ'
  have h₂ : W' = W := measure_eq_of_map_coordVec_eq_of_isTight hK' hK fun k c => (hm' k c).trans (hm k c).symm
  rw [h₂] at hc
  exact h.1.weakConv_recenter hf hc

end NonparametricBayes.PosteriorArray
end
