/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.ExchangeableMoments
public import NonparametricBayes.Posterior.WeakBorel
public import NonparametricBayes.Dirichlet.ProcessUpdate
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # De Finetti's theorem
An exchangeable sequence with values in a compact metrizable space is a mixture of sequences of independent variables with a common law. The laws of the averages of point masses have a cluster point, which is the mixing law. `DirectingMeasure` extends the theorem to standard Borel spaces. Ghosal and van der Vaart (2017) use this theorem for Theorem 14.7, p. 440.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.Exchangeable

variable {S : Type*} [MeasurableSpace S]

/-- The average of the point masses at the first `N+1` coordinates. -/
def pointAverage (N : ℕ) (x : ℕ → S) : ProbabilityMeasure S :=
  ⟨((N+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (N+1), Measure.dirac (x i),⟨by
    rw [smul_apply,sum_apply,Finset.sum_congr rfl fun _ _ => measure_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr N.succ_ne_zero) (ENNReal.natCast_ne_top _)⟩⟩

theorem measurable_pointAverage (N : ℕ) : Measurable (pointAverage (S := S) N) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
  simp only [smul_apply,sum_apply,smul_eq_mul]
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ => ?_) _
  exact (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (measurable_pi_apply _))

theorem integral_pointAverage {f : S → ℝ} (hf : Measurable f) (N : ℕ) (x : ℕ → S) :
    ∫ s, f s ∂(pointAverage N x : Measure S) = BridgeLimit.empirical f (prefixSample (N+1) x) := by
  have h (i : Fin (N+1)) : Integrable f (Measure.dirac (x i)) := integrable_dirac' hf.stronglyMeasurable (by finiteness)
  change ∫ s, f s ∂(((N+1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i : Fin (N+1), Measure.dirac (x i)) = _
  rw [integral_smul_measure,integral_finsetSum_measure fun i _ => h i,Finset.sum_congr rfl fun i _ => integral_dirac' f _ hf.stronglyMeasurable,
    ENNReal.toReal_inv,ENNReal.toReal_natCast]
  rfl

/-- The law of a sequence of independent variables with a common random law. -/
abbrev mixture (ν : Measure (ProbabilityMeasure S)) : Measure (ℕ → S) := iidMixture (sampleOnce S) ν

theorem integral_mixture {ν : Measure (ProbabilityMeasure S)} [IsProbabilityMeasure ν] {n : ℕ} {f : Fin n → S → ℝ} (hf : ∀ j, Measurable (f j))
    {C : ℝ} (hC : ∀ j s, abs (f j s) ≤ C) :
    ∫ x, ∏ j, f j (x j) ∂mixture ν = ∫ P : ProbabilityMeasure S, ∏ j, ∫ s, f j s ∂(P : Measure S) ∂ν := by
  have hb (x : ℕ → S) : ‖∏ j, f j (x j)‖ ≤ C^n := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hC j _).trans_eq ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have : IsProbabilityMeasure (mixture ν) := isProbabilityMeasure_iidMixture _ _
  have hi : Integrable (fun x : ℕ → S => ∏ j, f j (x j)) (mixture ν) :=
    .of_bound (Finset.measurable_fun_prod _ fun j _ => (hf j).comp (measurable_pi_apply _)).aestronglyMeasurable (C^n) (ae_of_all _ hb)
  have hm : Measurable fun x : ℕ → S => ∏ j, f j (x j) := Finset.measurable_fun_prod _ fun j _ => (hf j).comp (measurable_pi_apply _)
  let κ : Kernel (ProbabilityMeasure S) (ℕ → S) := independentKernel fun _ : ℕ => sampleOnce S
  have he : mixture ν = (ν ⊗ₘ κ).map Prod.snd := (Measure.snd_compProd ν κ).symm
  have h₁ : ∫ x, ∏ j, f j (x j) ∂mixture ν = ∫ p, ∏ j, f j (p.2 j) ∂(ν ⊗ₘ κ) := by
    rw [he]
    exact integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable
  have h₂ : Integrable (fun p : ProbabilityMeasure S × (ℕ → S) => ∏ j, f j (p.2 j)) (ν ⊗ₘ κ) :=
    .of_bound (hm.comp measurable_snd).aestronglyMeasurable (C^n) (ae_of_all _ fun p => hb p.2)
  refine h₁.trans ((Measure.integral_compProd h₂).trans (integral_congr_ae (ae_of_all _ fun P => ?_)))
  have h₃ := integral_map (μ := Measure.infinitePi fun _ : ℕ => (P : Measure S)) (measurable_prefixSample S n).aemeasurable
    (f := fun y : Fin n → S => ∏ j, f j (y j)) (Finset.measurable_fun_prod _ fun j _ => (hf j).comp (measurable_pi_apply _)).aestronglyMeasurable
  have h₄ : (Measure.infinitePi fun _ : ℕ => (P : Measure S)).map (prefixSample n) =
      sampleLaw P n := (measurePreserving_prefix (P : Measure S) n).map_eq
  rw [h₄] at h₃
  exact h₃.symm.trans (integral_fintype_prod_eq_prod f)

theorem sampleLaw_permute_eq (P : Measure S) [IsProbabilityMeasure P] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) : (sampleLaw P n).map (fun x => x ∘ σ) = sampleLaw P n := by
  have hs : Measurable fun x : Fin n → S => x ∘ σ := Measurable.of_eval fun j => measurable_pi_apply (σ j)
  refine (Measure.pi_eq fun s h => ?_).symm
  have h₁ : (fun x : Fin n → S => x ∘ σ) ⁻¹' (univ.pi s) = univ.pi fun j => s (σ.symm j) := by
    ext x
    simp only [mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Function.comp_apply]
    exact ⟨fun h j => by simpa only [Equiv.apply_symm_apply] using h (σ.symm j),fun h j => by simpa only [Equiv.symm_apply_apply] using h (σ j)⟩
  rw [Measure.map_apply hs (.univ_pi h),h₁,Measure.pi_pi]
  exact Equiv.prod_comp σ.symm fun j => P (s j)

theorem mixture_exchangeable (ν : Measure (ProbabilityMeasure S)) [IsProbabilityMeasure ν] : IsExchangeable (mixture ν) := by
  intro n σ
  have hs : Measurable fun x : Fin n → S => x ∘ σ := Measurable.of_eval fun j => measurable_pi_apply (σ j)
  rw [iidMixture_prefix_eq]
  have hκ : Measurable fun P : ProbabilityMeasure S => sampleLaw (sampleOnce S P) n := by
    have h : (fun P : ProbabilityMeasure S => sampleLaw (sampleOnce S P) n) = fun P => (independentKernel (fun _ : ℕ => sampleOnce S) P).map (prefixSample n) :=
      funext fun P => (measurePreserving_prefix (sampleOnce S P) n).map_eq.symm
    rw [h]
    exact (Measure.measurable_map _ (measurable_prefixSample S n)).comp (independentKernel fun _ : ℕ => sampleOnce S).measurable
  rw [Measure.map_bind hκ.aemeasurable hs.aemeasurable]
  exact Measure.bind_congr_right (ae_of_all _ fun P => sampleLaw_permute_eq (sampleOnce S P) σ)

/-- The laws of the prefixes determine the law of a sequence. -/
theorem eq_of_prefixes {μ ρ : Measure (ℕ → S)} [IsProbabilityMeasure μ] (h : ∀ n, μ.map (prefixSample n) = ρ.map (prefixSample n)) : μ = ρ := by
  have hμ : IsProjectiveLimit μ fun I : Finset ℕ => μ.map I.restrict := fun _ => rfl
  have : ∀ I : Finset ℕ, IsFiniteMeasure (μ.map I.restrict) := fun I => inferInstance
  refine hμ.unique fun I => ?_
  obtain ⟨n,hn⟩ : ∃ n, ∀ i ∈ I, i < n := ⟨I.sup id+1,fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
  let r (y : Fin n → S) (i : I) : S := y ⟨i,hn i i.2⟩
  have hr : Measurable r := Measurable.of_eval fun i => measurable_pi_apply _
  have e : (I.restrict : (ℕ → S) → I → S) = r ∘ prefixSample n := rfl
  change ρ.map I.restrict = μ.map I.restrict
  rw [e,← Measure.map_map hr (measurable_prefixSample S n),← Measure.map_map hr (measurable_prefixSample S n),h]

section Compact
variable [TopologicalSpace S] [CompactSpace S] [TopologicalSpace.MetrizableSpace S] [BorelSpace S]

theorem borelSpace_probabilityMeasure : BorelSpace (ProbabilityMeasure S) :=
  ⟨le_antisymm evaluation_le_weak_borel weak_borel_le_of_secondCountable⟩

theorem exists_compact {μ : Measure (ℕ → S)} [IsProbabilityMeasure μ] (hμ : IsExchangeable μ) :
    ∃ ν : Measure (ProbabilityMeasure S), IsProbabilityMeasure ν ∧ μ = mixture ν := by
  have hB : BorelSpace (ProbabilityMeasure S) := borelSpace_probabilityMeasure
  let L (N : ℕ) : ProbabilityMeasure (ProbabilityMeasure S) :=
    ⟨μ.map (pointAverage N),(Measure.isProbabilityMeasure_map_iff (measurable_pointAverage N).aemeasurable).mpr inferInstance⟩
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨ν,hν⟩ : ∃ ν, Tendsto L U (𝓝 ν) := by
    obtain ⟨ν,_,h⟩ := (isCompact_univ (X := ProbabilityMeasure (ProbabilityMeasure S))).ultrafilter_le_nhds (U.map L) (by simp)
    exact ⟨ν,h⟩
  refine ⟨ν,inferInstance,?_⟩
  have : IsProbabilityMeasure (mixture (ν : Measure (ProbabilityMeasure S))) :=
      isProbabilityMeasure_iidMixture _ _
  have key (n : ℕ) (f : Fin n → S →ᵇ ℝ) : ∫ x, ∏ j, f j (x j) ∂μ = ∫ x, ∏ j, f j (x j) ∂mixture (ν : Measure (ProbabilityMeasure S)) := by
    let C := ∑ j, ‖f j‖
    have hC (j : Fin n) (s : S) : abs (f j s) ≤ C :=
      ((f j).norm_coe_le_norm s).trans (Finset.single_le_sum (f := fun j => ‖f j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j))
    have hf (j : Fin n) : Measurable (f j) := (f j).continuous.measurable
    let g : ProbabilityMeasure S → ℝ := fun P => ∏ j, ∫ s, f j s ∂(P : Measure S)
    have hg : Continuous g := continuous_finsetProd _ fun j _ => ProbabilityMeasure.continuous_integral (f j)
    have h₁ := (tendsto_average hμ hf hC).comp ((tendsto_add_atTop_nat 1).mono_left hU)
    have h₂ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) (BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩)
    have h₃ (N : ℕ) : ∫ P, g P ∂(L N : Measure (ProbabilityMeasure S)) = ∫ x, ∏ j, BridgeLimit.empirical (f j) (prefixSample (N+1) x) ∂μ := by
      refine (integral_map (measurable_pointAverage N).aemeasurable hg.aestronglyMeasurable).trans ?_
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact Finset.prod_congr rfl fun j _ => integral_pointAverage (hf j) N x
    rw [integral_mixture hf hC]
    refine tendsto_nhds_unique h₁ (h₂.congr fun N => ?_)
    exact h₃ N
  refine eq_of_prefixes fun n => ?_
  have hp := measurable_prefixSample S n
  let e : (Fin n → S) → (Fin n → S) × Unit := fun y => (y,())
  have he : Measurable e := measurable_id.prodMk measurable_const
  have : IsProbabilityMeasure (μ.map (prefixSample n)) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((mixture (ν : Measure (ProbabilityMeasure S))).map (prefixSample n)) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have h₁ : (μ.map (prefixSample n)).map e = ((mixture (ν : Measure (ProbabilityMeasure S))).map (prefixSample n)).map e := by
    refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f g => ?_
    have h₂ : Measurable fun p : (Fin n → S) × Unit => (∏ i, f i (p.1 i))*g p.2 :=
      (Finset.measurable_fun_prod _ fun j _ => (f j).continuous.measurable.comp ((measurable_pi_apply _).comp measurable_fst)).mul (measurable_from_top.comp measurable_snd)
    have h₃ (ρ : Measure (ℕ → S)) : ∫ p, (∏ i, f i (p.1 i))*g p.2 ∂((ρ.map (prefixSample n)).map e) = (∫ x, ∏ j, f j (x j) ∂ρ)*g () := by
      rw [Measure.map_map he hp]
      exact (integral_map (he.comp hp).aemeasurable h₂.aestronglyMeasurable).trans (integral_mul_const (g ()) fun x : ℕ → S => ∏ j, f j (x j))
    rw [h₃,h₃,key]
  have h₂ := congrArg (Measure.map Prod.fst) h₁
  rw [Measure.map_map measurable_fst he,Measure.map_map measurable_fst he] at h₂
  exact (Measure.map_id.symm.trans h₂).trans Measure.map_id

end Compact
end NonparametricBayes.Exchangeable
