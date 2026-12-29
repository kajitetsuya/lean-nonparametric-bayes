/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterProcess
import NonparametricBayes.DirichletLimit.FiniteRamps
import EmpiricalProcess.Statistics.QuantileMap
import EmpiricalProcess.Statistics.ZEstimatorMedianConsistency

/-! # The two Kolmogorov tails under atomless sampling
GV (2017), Corollary 12.4, p. 365. Compare the actual posterior
with a randomly permuted balanced sign vector via a common
bounded-Lipschitz limit. Only the permutation calculation needs
a sample with distinct coordinates.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter Real
open scoped Topology ENNReal
namespace NonparametricBayes.DirichletDonsker
open BridgeLimit SignWalk

theorem isPointwiseMeasurable_iicIndicatorClass : IsPointwiseMeasurable iicIndicatorClass := by
  let u := fun t : ℚ => (Iic (t:ℝ)).indicator (fun _ => (1:ℝ))
  refine ⟨fun _ h => measurable_of_mem_iicIndicatorClass h,
    Set.range u,?_,countable_range _,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨(t:ℝ),rfl⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨q,hq,hlim⟩ := exists_seq_rat_gt_tendsto t
  refine ⟨u ∘ q,fun n => mem_range_self _,fun x => tendsto_const_nhds.congr' ?_⟩
  by_cases h : x ≤ t
  · filter_upwards with n
    exact (indicator_of_mem (show x ∈ Iic t from h) _).trans
      (indicator_of_mem (show x ∈ Iic (q n:ℝ) from h.trans (hq n).le) (fun _ => (1:ℝ))).symm
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_of_not_ge h))] with n hn
  simp [u,h,hn.not_ge]

theorem perm_integral {n : ℕ} (v : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    (∫ w, f w ∂permWeightLaw v) =
      (∑ σ : Equiv.Perm (Fin n), f (v ∘ σ))/(Fintype.card (Equiv.Perm (Fin n)):ℝ) := by
  rw [permWeightLaw,integral_smul_measure,integral_finsetSum_measure
    (fun _ _ => integrable_dirac (by finiteness)),Fintype.card_perm,Fintype.card_fin,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]
  simp only [integral_dirac]

theorem withoutReplacementWeights_two_mul_eq_signed {m : ℕ} (hm : 0 < m) :
    withoutReplacementWeights (2*m) m = signed (initialSigns m) := by
  have hp : 0 < (m:ℝ) := by positivity
  funext i
  unfold withoutReplacementWeights signed initialSigns step
  push_cast
  rw [show 2*(m:ℝ)-m = m by ring,div_self hp.ne',sqrt_one]
  by_cases hi : i.val < m <;> simp [hi]

theorem exchProc_abs_le_eq {m : ℕ} (hm : 0 < m)
    (x : Fin (2*m) → ℝ) (σ : Equiv.Perm (Fin (2*m))) (t : ℝ) :
    exchProc (fun _ hf => abs_le_one_of_mem_iicIndicatorClass hf) x
      (withoutReplacementWeights (2*m) m ∘ σ) (iicFn t) =
      (√(↑(2*m:ℕ):ℝ))⁻¹*rangeSum x (signed (initialSigns m) ∘ σ) t := by
  rw [exchProc,multProcLInf_apply]
  simp only [centeredWeights_comp_perm,centeredWeights_withoutReplacement (show m ≤ 2*m by omega)]
  rw [withoutReplacementWeights_two_mul_eq_signed hm,rangeSum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i ≤ t <;> simp [iicFn,h]

theorem permutation_ramps_bounds {m : ℕ} (hm : 0 < m) (x : Fin (2*m) → ℝ)
    (two : Bool) (a : ℝ) {d : ℝ} (hd : d ∈ Ioc (0:ℝ) 1) :
    let μ := exchCondLaw (fun _ hf => abs_le_one_of_mem_iicIndicatorClass hf)
      (permWeightLaw (withoutReplacementWeights (2*m) m)) x
    let v := ∫ z, rampTest iicFn two a d (fun i => z i) ∂μ
    d*averageHit x two (a+d) ≤ v ∧ v ≤ d*averageHit x two a := by
  intro μ v
  have h := mem_BL1_lInf_elem (lipschitzTest_rampTest iicFn two a hd)
  unfold v μ exchCondLaw
  rw [integral_map (continuous_exchProc _ _).measurable.aemeasurable
    h.2.continuous.aestronglyMeasurable,perm_integral]
  exact ramps_bounds (Y := fun σ i => exchProc (fun _ hf => abs_le_one_of_mem_iicIndicatorClass hf)
    x (withoutReplacementWeights (2*m) m ∘ σ) i) (exchProc_abs_le_eq hm x) two a hd.1

theorem ae_rampLimits_averageHit (P : Measure ℝ) [IsProbabilityMeasure P]
    {W : Measure (LInf iicIndicatorClass)} [IsProbabilityMeasure W]
    (hW : WeakConv (fun _ : ℕ => canonLaw P)
      (fun n ω => empProcLInf P (integrable_const 1)
        (fun _ hf => abs_le_one_of_mem_iicIndicatorClass hf) (row canonSample n ω)) atTop W) :
    ∀ᵐ ω ∂canonLaw P, ∀ two : Bool,
      RampLimits (fun m => averageHit (row canonSample (2*m) ω) two)
        (fun a d => ∫ z, rampTest iicFn two a d (fun i => z i) ∂W) := by
  have : Nonempty iicIndicatorClass := ⟨iicFn 0⟩
  let k := fun n : ℕ => n/2
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop.2 fun j => (eventually_ge_atTop (2*j)).mono fun n h => by unfold k;omega
  have hnk : Tendsto (fun n => n-k n) atTop atTop :=
    tendsto_atTop.2 fun j => (eventually_ge_atTop (2*j)).mono fun n h => by unfold k;omega
  obtain ⟨hl,hm,hv⟩ := withoutReplacementWeights_conditions
    (k := k) (fun n => Nat.div_le_self _ _) hk hnk
  let b := fun n => withoutReplacementWeights n (k n)
  obtain ⟨h₁,h₂,h₃⟩ := permWeightLaw_conditions b hl hm hv
  let hG := fun f (hf : f ∈ iicIndicatorClass) => abs_le_one_of_mem_iicIndicatorClass hf
  have hD := isDonskerL2_iicIndicatorClass P
  obtain ⟨V,hV,_,hw,h⟩ :=
    exists_weakConv_and_prodCondWeakConvOuterAS_exchProc_unconditional
      measurable_canonSample (iIndepFun_canonSample P) (identDistrib_canonSample P)
      (map_canonSample P 0) isPointwiseMeasurable_iicIndicatorClass (memLp_const 1) hG hD.2.1 hD.2.2
      (fun n => permWeightLaw (b n)) (fun n => isExchangeableLaw_permWeightLaw _)
      (by norm_num) h₁ h₂ h₃
  have he : V = W := hw.unique hW
  rw [he] at h
  simp only [Real.sqrt_one,one_smul,Measure.map_id'] at h
  have hconv := (TendstoAlmostUniformly.tendstoOuterAS h.1).tendstoAS
  have heven : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop.2 fun j => (eventually_ge_atTop j).mono fun n h => by omega
  filter_upwards [hconv] with ω hω
  intro two a _ d hd ε hε
  filter_upwards [(hω.comp heven).eventually (ge_mem_nhds hε),eventually_gt_atTop 0] with m hm hm'
  let x := row canonSample (2*m) ω
  let w := withoutReplacementWeights (2*m) m
  let Q := exchCondLaw hG (permWeightLaw w) x
  let g := fun z : LInf iicIndicatorClass => rampTest iicFn two a d (fun i => z i)
  have ht : dBL Q W ≤ ε := by
    have he := condBLDist_eq_dBL
      (Y := fun z u => exchProc hG (row canonSample (2*m) z) u)
      (ν := permWeightLaw (b (2*m))) (ω := ω)
      (continuous_exchProc hG x).measurable.aemeasurable W
    have he' : b (2*m) = w := by unfold b k w;rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [he'] at he
    simp only [Function.comp_apply] at hm
    rw [he'] at hm
    exact he.symm.trans_le hm
  have hlip : g ∈ BL1 (LInf iicIndicatorClass) :=
      mem_BL1_lInf_elem (lipschitzTest_rampTest iicFn two a hd)
  have hii := abs_le.mp ((abs_integral_sub_le_dBL (μ := Q) (ν := W) hlip).trans ht)
  have hp : d*averageHit x two (a+d) ≤ (∫ z, g z ∂Q) ∧
      (∫ z, g z ∂Q) ≤ d*averageHit x two a := permutation_ramps_bounds hm' x two a hd
  exact ⟨hp.1.trans (by linarith [hii.2] : (∫ z, g z ∂Q) ≤ (∫ z, g z ∂W)+ε),
    (show (∫ z, g z ∂W)-ε ≤ (∫ z, g z ∂Q) by linarith [hii.1]).trans hp.2⟩

theorem posterior_kolmogorov (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P]
    {α : Measure ℝ} [IsFiniteMeasure α] {D : Measure (ProbabilityMeasure ℝ)}
    [IsProbabilityMeasure D] (h : IsDirichletProcess α D)
    (R : ∀ n, Kernel (Fin n → ℝ) (ProbabilityMeasure ℝ)) [∀ n, IsMarkovKernel (R n)]
    (hR : ∀ n x, IsDirichletProcess (α+∑ j, Measure.dirac (x j)) (R n x)) :
    ∀ᵐ ω ∂canonLaw P, ∀ two : Bool, ∀ t : ℝ, 0 < t →
      Tendsto (fun n => cdfTail (R n (row canonSample n ω)) n two t) atTop
        (𝓝 (SignWalk.tail two t)) := by
  have : Nonempty iicIndicatorClass := ⟨iicFn 0⟩
  obtain ⟨W,hW,_,hw,_,hb⟩ := posterior_donskerL2 (isDonskerL2_iicIndicatorClass P)
    isPointwiseMeasurable_iicIndicatorClass isPointwiseMeasurable_iicIndicatorClass.1
      (fun _ hf => abs_le_one_of_mem_iicIndicatorClass hf)
    measurable_const (memLp_const 1) (integrable_const 1) h R hR
  have hp := ae_rampLimits_averageHit P hw
  have hx := ZEstimator.ae_injective_of_noAtoms measurable_canonSample
    (fun _ _ he => (iIndepFun_canonSample P).indepFun he)
    (identDistrib_canonSample P) (fun x => by rw [map_canonSample];exact measure_singleton _)
  filter_upwards [hb,hp,hx] with ω h₁ h₂ h₃
  intro two t ht
  refine tendsto_cdfTail h (c := iicFn) (f := fun f : iicIndicatorClass => (f : ℝ → ℝ))
    (fun _ => rfl) (x := fun n => row canonSample n ω)
    (R := fun n => R n (row canonSample n ω)) (fun n => hR _ _) h₁ two ?_ (h₂ two) ht
  exact .of_forall fun _ => fun _ _ h => Fin.ext (h₃ h)

end NonparametricBayes.DirichletDonsker
