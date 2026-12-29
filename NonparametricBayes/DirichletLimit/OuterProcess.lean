/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import EmpiricalProcess.Statistics.CopulaMapPiEmpirical
import EmpiricalProcess.Donsker.Permanence
import EmpiricalProcess.Statistics.RandomEmpiricalSurvival
import NonparametricBayes.DirichletLimit.ConditionalTransfer
import EmpiricalProcess.Statistics.BayesianBootstrap
import EmpiricalProcess.Statistics.ExchangeableBootstrapWeightLaws
import EmpiricalProcess.Statistics.ExchangeableBootstrapOuterAS
import EmpiricalProcess.Donsker.CharacterizationSufficiency
import EmpiricalProcess.Donsker.Characterization

/-! # Conditional Dirichlet posterior limits on an explicit product
GV (2017), Theorem 12.2, pp. 364–365. No measurable map from all
random probabilities to the sup norm space is assumed. Both
centerings use the same error on the simulation space.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped Topology ENNReal
namespace NonparametricBayes.DirichletDonsker
open BridgeLimit
attribute [local instance] BridgeLimit.isProbabilityMeasure_exponentials

variable {X : Type*} [MeasurableSpace X] {F : Set (X → ℝ)} {G : X → ℝ}
    {n : ℕ} {ν : Measure (LInf F)} [IsProbabilityMeasure ν]

omit [MeasurableSpace X] in
theorem mem_BL1_lInf_elem {φ : (F → ℝ) → ℝ} (h : LipschitzTest φ) :
    (fun z : LInf F => φ (fun i => z i)) ∈ BL1 (LInf F) := by
  refine ⟨fun _ => h.1 _,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
  exact h.2 _ _ _ (norm_nonneg _) (abs_apply_sub_le x y)

theorem controls_integral (hf : ∀ f ∈ F, Measurable f)
    (hG : ∀ f ∈ F, ∀ x, |f x| ≤ G x) (x : Fin n → X) :
    Controls x (fun f : F => (f : X → ℝ))
      (fun φ => ∫ z, φ (fun i => z i) ∂ν)
      (dBL (bayesCondLaw hG (expMeasure 1) x) ν) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  intro i φ hφ
  let ψ := fun z : LInf F => φ (fun j => z j)
  have ht : ψ ∈ BL1 (LInf F) := mem_BL1_lInf_elem hφ
  have hm := ht.2.continuous.measurable
  have he : (fun u => φ (bootstrap x i (fun f : F => (f : X → ℝ)) u)) =ᵐ[exponentials n]
      ψ ∘ bayesBootProc hG x := by
    have hn := Nat.zero_lt_of_lt i.isLt
    filter_upwards [ae_simultaneous_pos x i] with y hy
    refine congrArg φ (funext fun f => ?_)
    change √(n:ℝ)*(atMeasure f.val (weighted x i y)-empirical f.val x) =
      bayesBootProc hG x y f
    rw [hy.2 _ (hf f f.2),empirical,
      ← inv_sqrt_mul_bayesBootProc_apply hG hn x y hy.1.ne' f,
      mul_inv_cancel_left₀ (by positivity : √(n:ℝ) ≠ 0)]
  refine ⟨(hm.comp (measurable_bayesBootProc hG x)).aemeasurable.congr he.symm,?_⟩
  have hh := abs_integral_sub_le_dBL (μ := bayesCondLaw hG (expMeasure 1) x)
    (ν := ν) ht
  rw [integral_congr_ae he]
  rw [bayesCondLaw,integral_map (measurable_bayesBootProc hG x).aemeasurable
    hm.aestronglyMeasurable] at hh
  exact hh

theorem posterior_donskerL2 {P α : Measure X} [IsProbabilityMeasure P] [IsFiniteMeasure α]
    [Nonempty F] (hd : IsDonskerL2 P F) (hp : IsPointwiseMeasurable F)
    (hf : ∀ f ∈ F, Measurable f) (hG : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (hg : Measurable G) (h₂ : MemLp G 2 P) (hi : Integrable G α)
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → X) (ProbabilityMeasure X)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n x, IsDirichletProcess (α+∑ j, Measure.dirac (x j)) (R n x)) :
    ∃ W : Measure (LInf F), IsProbabilityMeasure W ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P (h₂.integrable one_le_two) hG (row canonSample n ω))
        atTop W ∧
      (∀ k (φ : Fin k → F), W.map (coordVec φ) = multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : X → ℝ))) ∧
      ∀ᵐ ω ∂canonLaw P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        Brackets α D (row canonSample n ω) (fun f : F => (f : X → ℝ))
          (R n (row canonSample n ω)) (fun φ => ∫ z, φ (fun i => z i) ∂W) ε := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨hex,L,hL,hlay,hmax,hW⟩ := bayesWeightLaw_conditions (expMeasure 1)
    ae_nonneg_expMeasure_one (by rw [integral_id_expMeasure_one];exact zero_lt_one)
    lorentzNorm_expMeasure_one_ne_top
  have he : ((∫ x, x ^ 2 ∂expMeasure 1) / (∫ x, x ∂expMeasure 1) ^ 2 - 1) = 1 := by
    rw [integral_id_expMeasure_one,integral_sq_expMeasure_one];norm_num
  rw [he] at hW
  obtain ⟨W,hprob,hK,hweak,hboot⟩ :=
    exists_weakConv_and_prodCondWeakConvOuterAS_exchProc_unconditional
      measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P)
      (map_canonSample P 0) hp h₂ hG hd.2.1 hd.2.2
      (bayesWeightLaw (expMeasure 1)) hex hL hlay hmax hW
  refine ⟨W,hprob,hK,hweak,?_,?_⟩
  · intro k φ
    exact (hweak.map (continuous_coordVec φ)).unique
      (weakConv_coordVec_empProcLInfOf (isPointwiseCenteredBounded_of_envelope
        (h₂.integrable one_le_two) hG) hf hd.1 φ)
  simp only [Real.sqrt_one,one_smul,Measure.map_id'] at hboot
  have hconv := (TendstoAlmostUniformly.tendstoOuterAS hboot.1).tendstoAS
  have hme (i : ℕ) : MeasurePreserving (canonSample i) (canonLaw P) P :=
    ⟨measurable_canonSample i,map_canonSample P i⟩
  have hs := ae_tendsto_empirical hme (iIndepFun_canonSample P) hg (h₂.integrable one_le_two)
  obtain ⟨f₀⟩ := (inferInstance : Nonempty F)
  have hn (z) : 0 ≤ G z := (abs_nonneg _).trans (hG _ f₀.2 z)
  filter_upwards [hconv,hs] with ω hω hx
  let x := fun n => row canonSample n ω
  let r := fun n => dBL (bayesCondLaw hG (expMeasure 1) (x n)) W
  have hr : Tendsto r atTop (𝓝 0) := by
    refine hω.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    have hz : ∀ᵐ y ∂(Measure.pi fun _ : Fin n => expMeasure 1), ∑ j, y j ≠ 0 :=
      (ae_sum_pos_and_onFace_one (⟨0,hn'⟩ : Fin n)).mono fun _ hy => hy.1.ne'
    refine Eq.trans (condBLDist_eq_dBL
      (Y := fun z w => exchProc hG (row canonSample n z) w)
      (ν := bayesWeightLaw (expMeasure 1) n) (ω := ω)
      (continuous_exchProc hG (x n)).measurable.aemeasurable W) ?_
    exact congrArg (fun μ => dBL μ W) (exchCondLaw_bayesWeightLaw hG _ (x n) hz)
  exact eventually_brackets_posterior_transfer h hg hi hn (fun j : F => hf _ j.2)
      (fun j => hG _ j.2)
    (Q := fun n => R n (x n)) (.of_forall fun n => hR _ _)
    (.of_forall fun n => controls_integral hf hG (x n)) hr hx

theorem posterior_donsker {P α : Measure X} [IsProbabilityMeasure P] [IsFiniteMeasure α]
    [Nonempty F] (hd : IsDonsker P F) (hp : IsPointwiseMeasurable F)
    (hG : ∀ f ∈ F, ∀ z, |f z| ≤ G z)
    (hg : Measurable G) (h₂ : MemLp G 2 P) (hi : Integrable G α)
    {D : Measure (ProbabilityMeasure X)} [IsProbabilityMeasure D] (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → X) (ProbabilityMeasure X)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n x, IsDirichletProcess (α+∑ j, Measure.dirac (x j)) (R n x)) :
    ∃ W : Measure (LInf F), IsProbabilityMeasure W ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf F), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      WeakConv (fun _ : ℕ => canonLaw P)
        (fun n ω => empProcLInf P (h₂.integrable one_le_two) hG (row canonSample n ω))
        atTop W ∧
      (∀ k (φ : Fin k → F), W.map (coordVec φ) = multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : X → ℝ))) ∧
      ∀ᵐ ω ∂canonLaw P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        Brackets α D (row canonSample n ω) (fun f : F => (f : X → ℝ))
          (R n (row canonSample n ω)) (fun φ => ∫ z, φ (fun i => z i) ∂W) ε := by
  have h₁ : ∀ f ∈ F, MemLp f 2 P := fun f h =>
    h₂.mono' (hp.1 f h).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs];exact hG f h x)
  have hm : ∀ f ∈ F, |∫ z, f z ∂P| ≤ ∫ z, G z ∂P :=
    fun _ hf => abs_integral_le_integral_of_envelope (h₂.integrable one_le_two) hG hf
  exact posterior_donskerL2 (hd.isDonskerL2 hp.1 h₁ hm) hp hp.1 hG hg h₂ hi h R hR

section Orthants
/-! Closed lower orthants: GV (2017), Example 12.3, p. 365. -/
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem range_indicator_Iic_le_erealOrthantClass :
    Set.range (fun t : ι → ℝ => (Iic t).indicator (1 : (ι → ℝ) → ℝ)) ⊆
    erealOrthantClass ι := by
  rintro _ ⟨t,rfl⟩
  exact ⟨fun j => t j,congrArg (fun S : Set (ι → ℝ) => S.indicator (1 : (ι → ℝ) → ℝ))
    (erealOrthant_coe t)⟩

theorem isPointwiseMeasurable_orthant : IsPointwiseMeasurable
    (Set.range (fun t : ι → ℝ => (Iic t).indicator (1 : (ι → ℝ) → ℝ))) := by
  let u : (ι → ℚ) → (ι → ℝ) → ℝ := fun t => (Iic (fun i => (t i:ℝ))).indicator 1
  refine ⟨fun _ hf => (measurable_and_abs_le_one_of_mem_erealOrthantClass
    (range_indicator_Iic_le_erealOrthantClass hf)).1,Set.range u,?_,countable_range _,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,rfl⟩
  rintro _ ⟨t,rfl⟩
  choose a ha hb using fun i => exists_seq_rat_gt_tendsto (t i)
  refine ⟨fun n => u (fun i => a i n),fun _ => mem_range_self _,fun x => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  have he : ∀ᶠ n in atTop, ∀ i, x i ≤ a i n ↔ x i ≤ t i := by
    apply eventually_all.mpr
    intro i
    by_cases h : x i ≤ t i
    · exact .of_forall fun n => ⟨fun _ => h,fun _ => h.trans (ha i n).le⟩
    filter_upwards [(hb i).eventually (gt_mem_nhds (lt_of_not_ge h))] with n hn
    exact ⟨fun h' => (hn.not_ge h').elim,fun h' => (h h').elim⟩
  filter_upwards [he] with n hn
  have hx : x ∈ Iic (fun i => (a i n:ℝ)) ↔ x ∈ Iic t := forall_congr' hn
  unfold u
  by_cases hu : x ∈ Iic t
  · rw [indicator_of_mem hu,indicator_of_mem (hx.mpr hu)]
  rw [indicator_of_notMem hu,indicator_of_notMem (mt hx.mp hu)]

theorem posterior_cdf {P α : Measure (ι → ℝ)} [IsProbabilityMeasure P] [IsFiniteMeasure α]
    {D : Measure (ProbabilityMeasure (ι → ℝ))} [IsProbabilityMeasure D]
    (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → ι → ℝ) (ProbabilityMeasure (ι → ℝ)))
    [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n x, IsDirichletProcess (α+∑ j, Measure.dirac (x j)) (R n x)) :
    let C := Set.range (fun t : ι → ℝ => (Iic t).indicator (1 : (ι → ℝ) → ℝ))
    ∃ W : Measure (LInf C), IsProbabilityMeasure W ∧
      (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf C), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (φ : Fin k → C), W.map (coordVec φ) = multivariateGaussian 0
        (empiricalCovMatrix (canonLaw P) canonSample fun j => (φ j : (ι → ℝ) → ℝ))) ∧
      ∀ᵐ ω ∂canonLaw P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        Brackets α D (row canonSample n ω) (fun f : C => (f : (ι → ℝ) → ℝ))
          (R n (row canonSample n ω)) (fun φ => ∫ z, φ (fun i => z i) ∂W) ε := by
  intro C
  have : Nonempty C := ⟨⟨_,(0 : ι → ℝ),rfl⟩⟩
  have hp : IsPointwiseMeasurable C := isPointwiseMeasurable_orthant
  obtain ⟨W,hW,hK,_,hm,ha⟩ := posterior_donskerL2
    ((isDonskerL2_erealOrthantClass P).mono range_indicator_Iic_le_erealOrthantClass) hp hp.1
    (G := fun _ => 1) (fun _ hf => (measurable_and_abs_le_one_of_mem_erealOrthantClass
      (range_indicator_Iic_le_erealOrthantClass hf)).2) measurable_const (memLp_const 1)
        (integrable_const 1) h R hR
  exact ⟨W,hW,hK,hm,ha⟩

end Orthants

end NonparametricBayes.DirichletDonsker
