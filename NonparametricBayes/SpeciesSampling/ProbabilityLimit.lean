/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.MeanPaths

/-! # The Bernstein–von Mises theorem in probability for the Pitman–Yor posterior
Franssen and van der Vaart (2022), Theorem 1, PDF p. 5–6, and GV (2017), Lemma 14.39, p. 471. The class is a Donsker class for the true law, and, if the discount is positive, the integrals of the class form a Donsker class for the Pitman–Yor law with concentration equal to the discount. The sample space is standard Borel. The functions are measurable and square integrable, and the envelope is measurable and integrable under the true law and under the base measure. The posterior laws converge in probability in the space of bounded functions. If the envelope is square integrable under the true law, then the convergence holds for almost every data sequence, with the same limit. Convergence in probability is stated with the bounded Lipschitz distance, outer expectations, and outer probabilities. The kernel is the posterior law if the base measure has no atoms, as in the paper.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.MeanPosterior
open PosteriorArray SpeciesSampling DistinctAverages DirichletAverages RandomMixture RandomLimit EmpiricalProcess.CubeRoot
open BridgeLimit (atMeasure)

variable {S : Type*} [MeasurableSpace S] {s : StickParameters} {G : Measure S} [hG : IsProbabilityMeasure G] {T : Type*} {f : T → S → ℝ} {F : S → ℝ} {P₀ : Measure S}

/-- A totally bounded family is approximated by finitely many of its members. -/
theorem exists_places_lt {X : Type*} [PseudoMetricSpace X] {φ : T → X}
    (h : TotallyBounded (range φ)) {δ : ℝ} (hδ : 0 < δ) : ∃ (k : ℕ) (c : Fin k → T) (e : T → Fin k),
      ∀ t, dist (φ t) (φ (c (e t))) < δ := by
  obtain ⟨A,hA,hf,hc⟩ := Metric.finite_approx_of_totallyBounded h δ hδ
  have := hf.fintype
  let i := Fintype.equivFin A
  choose b hb using fun a : A => hA a.2
  have h₁ (t : T) : ∃ a : A, dist (φ t) a < δ := by
    obtain ⟨a,ha,h₂⟩ := mem_iUnion₂.mp (hc ⟨t,rfl⟩)
    exact ⟨⟨a,ha⟩,h₂⟩
  choose e he using h₁
  refine ⟨_,fun j => b (i.symm j),fun t => i (e t),fun t => ?_⟩
  beta_reduce
  rw [i.symm_apply_apply,hb]
  exact he t

/-- The class as a part of a product of two spaces of square integrable functions. -/
def position (hf : MeanEnvelope F f G) (hl : ∀ t, MemLp (f t) 2 P₀) (s : StickParameters) (t : T) : Lp ℝ 2 P₀ × Lp ℝ 2 (baseLaw s G) :=
  ((hl t).toLp,√s.discount • (hf.process_memLp (withConcentration s s.discount) t).toLp)

theorem position_close (hf : MeanEnvelope F f G) (hl : ∀ t, MemLp (f t) 2 P₀) {δ : ℝ} {t u : T} (h : dist (position hf hl s t) (position hf hl s u) < δ) : Close s G P₀ F f δ t u := by
  rw [Prod.dist_eq] at h
  refine ⟨?_,?_⟩
  · have h₁ := (le_max_left _ _).trans_lt h
    unfold position at h₁
    rwa [dist_edist,Lp.edist_toLp_toLp] at h₁
  · have h₁ := (le_max_right _ _).trans_lt h
    unfold position at h₁
    rw [dist_smul₀,Real.norm_of_nonneg (Real.sqrt_nonneg _),dist_edist,Lp.edist_toLp_toLp] at h₁
    exact h₁

theorem position_totallyBounded [IsProbabilityMeasure P₀] (hf : MeanEnvelope F f G) (hl : ∀ t, MemLp (f t) 2 P₀) (hd : IsDonskerL2 P₀ (range f)) (hQ : ProcessDonsker s G F f) : TotallyBounded (range (position hf hl s)) := by
  have h₁ := donsker_totallyBounded hl hd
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

/-- Finite approximations of the class. -/
theorem exists_nets_iff [IsProbabilityMeasure P₀] (hf : MeanEnvelope F f G)
    (hl : ∀ t, MemLp (f t) 2 P₀) (hd : IsDonskerL2 P₀ (range f)) (hQ : ProcessDonsker s G F f) :
    ∃ N : Nets T, ∀ m t u, N.near m t u ↔ Close s G P₀ F f (1/((m : ℝ)+1)) t u := by
  choose k c e h using fun m :
      ℕ => exists_places_lt (position_totallyBounded (s := s) hf hl hd hQ)
        (show 0 < 1/((m : ℝ)+1) by positivity)
  refine ⟨⟨k,c,e,fun m => Close s G P₀ F f (1/((m : ℝ)+1)),fun {m m'} hm {t u} h₁ => ?_,fun m t => position_close hf hl (h m t)⟩,fun m t u => Iff.rfl⟩
  have h₂ : 1/((m' : ℝ)+1) ≤ 1/((m : ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
  exact ⟨h₁.1.trans_le h₂,h₁.2.trans_le h₂⟩

section Oscillation
variable [StandardBorelSpace S] [IsProbabilityMeasure P₀] {N : Nets T}

/-- The posterior law of the process gives small probability to large oscillations, with large probability of the data. -/
theorem exists_eventually_oscillation_le (hf : MeanEnvelope F f G) (hi : Integrable F P₀)
    (hd : IsDonskerL2 P₀ (range f)) (hQ : ProcessDonsker s G F f)
      (hN : ∀ m t u, N.near m t u ↔ Close s G P₀ F f (1/((m : ℝ)+1)) t u) {ε κ : ℝ} (hε : 0 < ε)
        (hκ : 0 < κ) :
    ∃ m, ∀ᶠ n in atTop, canonLaw P₀ {ω | ENNReal.ofReal κ < speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω) (bridgeProcess s G f ω n ⁻¹' N.osc m ε)} ≤ ENNReal.ofReal κ := by
  have he : 0 < ε*κ/240 := by positivity
  have hκ₃ : 0 < κ/3 := by positivity
  obtain ⟨δ₁,hδ₁,h₁⟩ := exists_weight hd hf.envelope_measurable hi hf.bound he hκ₃
  obtain ⟨δ,hδ,h₂⟩ :=
      exists_eventually_measure_speciesPosterior_prefixSample_le (s := s) hf
        (fun t => hd.1 _ ⟨t,rfl⟩) hQ (∫ x, F x ∂P₀+1) hε hκ hδ₁
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m,?_⟩
  filter_upwards
      [h₁,h₂,eventually_average_le hd hf.measurable hi hf.bound he hκ₃,
        eventually_envelope_le hf.envelope_measurable hi hκ₃] with n k₁ k₂ k₃ k₄
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add k₁ k₃)) k₄).trans_eq ?_))
  · by_contra hc
    rw [mem_union,mem_union,not_or,not_or] at hc
    refine (not_lt.mpr ((measure_mono ?_).trans (k₂ ω (not_not.mp hc.1.2) (not_not.mp hc.1.1) (not_not.mp hc.2)))) hω
    rintro P ⟨t,u,h₃,h₄⟩
    have h₅ := (hN m t u).mp h₃
    exact ⟨t,u,⟨h₅.1.trans hm,h₅.2.trans hm⟩,h₄⟩
  · rw [← ENNReal.ofReal_add hκ₃.le hκ₃.le,← ENNReal.ofReal_add (by positivity) hκ₃.le]
    congr 1
    ring

/-- The oscillation is small for almost every data sequence when the envelope is square integrable under the true law. -/
theorem ae_exists_eventually_measure_speciesPosterior_prefixSample_le (hf : MeanEnvelope F f G)
    (hF : MemLp F 2 P₀) (hd : IsDonskerL2 P₀ (range f)) (hQ : ProcessDonsker s G F f)
      (hN : ∀ m t u, N.near m t u ↔ Close s G P₀ F f (1/((m : ℝ)+1)) t u) :
    ∀ᵐ ω ∂canonLaw P₀, ∀ ε κ : ℝ, 0 < ε → 0 < κ → ∃ m, ∀ᶠ n in atTop, speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω) (bridgeProcess s G f ω n ⁻¹' N.osc m ε) ≤ ENNReal.ofReal κ := by
  have hi := hF.integrable one_le_two
  filter_upwards
      [uniformPath_ae hd hf.measurable hf.envelope_measurable hF hf.bound,
        ae_tendsto_envelope hf.envelope_measurable hi] with ω h₁ h₂ ε κ hε hκ
  have he : 0 < ε*κ/240 := by positivity
  obtain ⟨δ₁,hδ₁,h₃⟩ := h₁.weights _ he
  obtain ⟨δ,hδ,h₄⟩ :=
      exists_eventually_measure_speciesPosterior_prefixSample_le (s := s) hf
        (fun t => hd.1 _ ⟨t,rfl⟩) hQ (∫ x, F x ∂P₀+1) hε hκ hδ₁
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m,?_⟩
  filter_upwards [h₃,h₄,h₁.average _ he,h₂.eventually (ge_mem_nhds (lt_add_one _))] with n k₁ k₂ k₃ k₄
  refine (measure_mono ?_).trans (k₂ ω k₃ k₁ k₄)
  rintro P ⟨t,u,h₅,h₆⟩
  have h₇ := (hN m t u).mp h₅
  exact ⟨t,u,⟨h₇.1.trans hm,h₇.2.trans hm⟩,h₆⟩

end Oscillation

/-- The conditions on the class. The envelope is only integrable. -/
structure MeanPair (s : StickParameters) (G P₀ : Measure S) [IsProbabilityMeasure G] [IsProbabilityMeasure P₀] (F : S → ℝ) (f : T → S → ℝ) : Prop where
  envelope : MeanEnvelope F f G
  integrable : Integrable F P₀
  square : ∀ t, MemLp (f t) 2 P₀
  point : IsDonsker P₀ (range f)
  process : 0 < s.discount → IsDonsker (baseLaw s G) (range fun t => cutMean F (f t))

/-- The conclusions of the theorem. The posterior law of the process `X` has a tight Gaussian limit with covariance `C` in probability. If the envelope is square integrable under the true law, then the limit holds for almost every data sequence. -/
structure HasLimit [MeasurableEq S] (s : StickParameters) (G P₀ : Measure S) [IsProbabilityMeasure G] (F : S → ℝ) (X : (ℕ → S) → ℕ → ProbabilityMeasure S → LInf T) (C : T → T → ℝ) (W : Measure (LInf T)) : Prop where
  prob : IsProbabilityMeasure W
  tight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K
  values : ∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => C (c j) (c l))
  probability : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => Measure.infinitePi (fun _ : ℕ => P₀) {ω | ε < supBL1 (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (X ω) W n}) atTop (𝓝 0)
  almost : MemLp F 2 P₀ → ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P₀), WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (X ω) atTop W

section Main
variable [StandardBorelSpace S] [IsProbabilityMeasure P₀]

omit [StandardBorelSpace S] in
theorem MeanPair.donskerL2 (h : MeanPair s G P₀ F f) : IsDonskerL2 P₀ (range f) :=
  h.point.isDonskerL2 (M := ∫ x, F x ∂P₀) (by rintro _ ⟨t,rfl⟩; exact h.envelope.measurable t) (by rintro _ ⟨t,rfl⟩; exact h.square t)
    (by rintro _ ⟨t,rfl⟩; exact norm_integral_le_of_norm_le (f := f t) h.integrable (ae_of_all _ (h.envelope.bound t)))

omit [StandardBorelSpace S] in
theorem MeanPair.processDonsker_processL2 (h : MeanPair s G P₀ F f) : ProcessDonsker s G F f :=
    fun h₀ =>
  (h.process h₀).isDonskerL2 (M := ∫ P, cutMean F F P ∂baseLaw s G) (by rintro _ ⟨t,rfl⟩; exact measurable_cutMean h.envelope.envelope_measurable (h.envelope.measurable t)) (by rintro _ ⟨t,rfl⟩; exact h.envelope.process_memLp _ t)
    (by rintro _ ⟨t,rfl⟩; exact norm_integral_le_of_norm_le (f := cutMean F (f t))
          (h.envelope.integrable_cutMean _)
            (ae_of_all _ fun P => abs_cutMean_le (h.envelope.bound t) P))

/-- The laws of finitely many values converge along a choice of the data if the processes converge. -/
theorem tendsto_dBL_map_values (hf : MeanEnvelope F f G) {W : Measure (LInf T)}
    [IsProbabilityMeasure W] {ω : ℕ → ℕ → S}
      (h : WeakConv (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n (ω n)))
        (fun n => bridgeProcess s G f (ω n) n) atTop W) {k : ℕ} (c : Fin k → T) :
    Tendsto (fun n => dBL ((speciesPosterior (pitmanYorWeights s) G n (prefixSample n (ω n))).map fun P => MeanPosterior.values s G f c n (ω n,P)) (W.map (coordVec c))) atTop (𝓝 0) := by
  have hc : Measurable (coordVec c) := (continuous_coordVec c).measurable
  have : IsProbabilityMeasure (W.map (coordVec c)) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have hm (n : ℕ) : Measurable fun P => MeanPosterior.values s G f c n (ω n,P) := (measurable_values s G hf.measurable c n).comp measurable_prodMk_left
  have hp (n : ℕ) : IsProbabilityMeasure ((speciesPosterior (pitmanYorWeights s) G n (prefixSample n (ω n))).map fun P => MeanPosterior.values s G f c n (ω n,P)) := (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).mpr inferInstance
  have h₃ := h.map (continuous_coordVec c)
  refine tendsto_dBL fun g => (h₃ g).congr fun n => ?_
  have hv := ae_bridgeProcess_eq_sqrt (s := s) hf n (ω n)
  have h₅ : outerExp (speciesPosterior (pitmanYorWeights s) G n (prefixSample n (ω n))) (fun P => g (coordVec c (bridgeProcess s G f (ω n) n P))) = outerExp (speciesPosterior (pitmanYorWeights s) G n (prefixSample n (ω n))) (fun P => g (MeanPosterior.values s G f c n (ω n,P))) :=
    outerExp_congr_of_eq_off_null (isBoundedMap_comp g _) (isBoundedMap_comp g _) hv fun P hP => congrArg g (congrArg (WithLp.toLp 2) (funext fun j => (not_not.mp hP) (c j)))
  refine h₅.trans ?_
  rw [outerExp_eq_integral (isBoundedMap_comp g _) (g.continuous.measurable.comp (hm n)),integral_map (hm n).aemeasurable g.continuous.aestronglyMeasurable]

/-- The distance of the process to a law, as a function of the data. -/
def limitGap (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] (X : (ℕ → S) → ℕ → ProbabilityMeasure S → LInf T) (W : Measure (LInf T)) (n : ℕ) (ω : ℕ → S) : ℝ :=
  supBL1 (fun n => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω)) (X ω) W n

/-- The marginal laws of a limit in probability. -/
theorem map_coordVec_eq_limitLaw (hf : MeanEnvelope F f G) (hl : ∀ t, MemLp (f t) 2 P₀)
    {W : Measure (LInf T)} [IsProbabilityMeasure W]
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => canonLaw P₀ {ω | ε < limitGap s G (bridgeProcess s G f) W n ω}) atTop (𝓝 0)) {k : ℕ} (c : Fin k → T) : W.map (coordVec c) = limitLaw s G P₀ f c := by
  obtain ⟨ω,h₁,h₂⟩ :=
      DataPaths.exists_two_paths (fun n ω => supBL1_nonneg n) (fun n ω => dBL_nonneg _ _) h fun ε hε
        => tendsto_measure_canonLaw_setOf_lt s hf hl c hε
  have : IsProbabilityMeasure (W.map (coordVec c)) := (Measure.isProbabilityMeasure_map_iff (continuous_coordVec c).measurable.aemeasurable).mpr inferInstance
  have h₄ := tendsto_dBL_map_values hf (weakConv_of_tendsto_supBL1 h₁) c
  simp only [map_coordVec_bridgeProcess_eq_map_values hf] at h₂
  have hp (n : ℕ) : IsProbabilityMeasure ((speciesPosterior (pitmanYorWeights s) G n (prefixSample n (ω n))).map fun P => MeanPosterior.values s G f c n (ω n,P)) := (Measure.isProbabilityMeasure_map_iff ((measurable_values s G hf.measurable c n).comp measurable_prodMk_left).aemeasurable).mpr inferInstance
  have h₃ := h₄.add h₂
  rw [add_zero] at h₃
  have h₅ : dBL (W.map (coordVec c)) (limitLaw s G P₀ f c) ≤ 0 := ge_of_tendsto' h₃ fun n => by
    rw [dBL_comm _ (W.map (coordVec c))]
    exact dBL_triangle _ _ _
  exact (dBL_eq_zero_iff _ _).mp (le_antisymm h₅ (dBL_nonneg _ _))

/-- **The Bernstein–von Mises theorem for a Donsker class**, in probability and for almost every data sequence, with one limit. -/
theorem MeanPair.exists_limit (h : MeanPair s G P₀ F f) : ∃ W : Measure (LInf T),
    HasLimit s G P₀ F (bridgeProcess s G f)
      (fun t u => limitCovariance s G P₀ ((diffusePart P₀).real univ) (f t) (f u)) W := by
  have hf := h.envelope
  obtain ⟨N,hN⟩ := exists_nets_iff hf h.square h.donskerL2 h.processDonsker_processL2
  have h₁ (m : ℕ) (ε : ℝ) (hε : 0 < ε) :=
      tendsto_measure_canonLaw_setOf_lt s hf h.square (N.point m) hε
  have h₂ (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :=
      exists_eventually_oscillation_le (N := N) hf h.integrable h.donskerL2
        h.processDonsker_processL2 hN hε hκ
  obtain ⟨W,hW⟩ :=
      RandomLimit.exists_limit (N := N) (Q := canonLaw P₀)
        (p := fun n ω => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω))
          (x := fun n ω => bridgeProcess s G f ω n) (Γ := fun m => limitLaw s G P₀ f (N.point m))
    (fun n ω t => bridge_aemeasurable hf n ω t) (fun m => inferInstance) h₁ h₂
  have := hW.prob
  have h₃ (ε : ℝ) (hε : 0 < ε) :=
      hW.tendsto_measure_setOf_lt_supBL1 (Q := canonLaw P₀)
        (p := fun n ω => speciesPosterior (pitmanYorWeights s) G n (prefixSample n ω))
          (x := fun n ω => bridgeProcess s G f ω n)
            (Eventually.of_forall fun n ω t => bridge_aemeasurable hf n ω t) h₁ h₂ hε
  refine ⟨W,hW.prob,hW.tight,fun k c => map_coordVec_eq_limitLaw hf h.square h₃ c,h₃,fun hF => ?_⟩
  filter_upwards
      [ae_exists_eventually_measure_speciesPosterior_prefixSample_le (N := N) hf hF h.donskerL2
        h.processDonsker_processL2 hN,ae_all_iff.mpr fun m => ae_tendsto_marginGap s hf h.square
          (N.point m)] with ω h₄ h₅
  exact hW.weakConv_path (Eventually.of_forall fun n t => bridge_aemeasurable hf n ω t) h₅ h₄

end Main

end NonparametricBayes.MeanPosterior
end
