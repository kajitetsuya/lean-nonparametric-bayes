/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.ProcessBrackets
import EmpiricalProcess.Donsker.Sequential
import EmpiricalProcess.Donsker.UniformEntropyDiscrete

/-! # Uniform entropy for integrals under the Pitman–Yor process
The last claim of GV (2017), Lemma 14.39, p. 471, for uniform entropy. A class of functions with finite uniform entropy integral, with an envelope that is square integrable under the true law and the base measure, satisfies the conditions of the Bernstein–von Mises theorem if every function is a pointwise limit of a sequence from a countable part of the class. Separated integrals under a sample of laws come from functions that are separated under the average of the laws, and then under a sample from this average.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.PosteriorArray
open SpeciesSampling DistinctAverages DirichletAverages RandomMixture BridgeLimit EmpiricalProcess.CubeRoot

/-- The conditions on a class depend only on the functions outside one null set. -/
theorem donsker_congr {X T : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {g h : T → X → ℝ} (hgh : ∀ᵐ x ∂μ, ∀ t, g t x = h t x) (hd : IsDonskerL2 μ (range g)) : IsDonskerL2 μ (range h) := by
  have e₁ (t : T) : g t =ᵐ[μ] h t := hgh.mono fun x hx => hx t
  have e₂ (t u : T) : eLpNorm (g t-g u) 2 μ = eLpNorm (h t-h u) 2 μ := eLpNorm_congr_ae ((e₁ t).sub (e₁ u))
  refine ⟨?_,fun ε hε => ?_,fun x hx η hη => ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact (hd.1 _ ⟨t,rfl⟩).ae_eq (e₁ t)
  · classical
    obtain ⟨N,hN,h₁⟩ := hd.2.1 ε hε
    choose k hk using fun v : N => hN v.2
    refine ⟨Finset.univ.image fun v => h (k v),?_,?_⟩
    · intro v hv
      obtain ⟨w,-,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨_,rfl⟩
    · rintro _ ⟨t,rfl⟩
      obtain ⟨v,hv,h₂⟩ := h₁ (g t) ⟨t,rfl⟩
      refine ⟨h (k ⟨v,hv⟩),Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
      rw [← e₂,hk]
      exact h₂
  · obtain ⟨δ,hδ,h₁⟩ := hd.2.2 x hx η hη
    have h₂ : ∀ᵐ ω ∂canonLaw μ, ∀ i : ℕ, ∀ t, g t (ω i) = h t (ω i) := ae_all_iff.mpr fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).quasiMeasurePreserving.ae (p := fun y => ∀ t, g t y = h t y) hgh
    refine ⟨δ,hδ,h₁.mono fun n hn => (measure_mono_ae ?_).trans hn⟩
    filter_upwards [h₂] with ω hω
    rintro ⟨_,⟨t,rfl⟩,_,⟨u,rfl⟩,h₃,h₄⟩
    refine ⟨g t,⟨t,rfl⟩,g u,⟨u,rfl⟩,by rwa [e₂],?_⟩
    have h₅ : empProc μ (g t-g u) (fun i : Fin n => canonSample i ω) = empProc μ (h t-h u) (fun i : Fin n => canonSample i ω) := by
      unfold empProc
      rw [integral_congr_ae ((e₁ t).sub (e₁ u))]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have h₆ (t : T) : g t (canonSample (i : ℕ) ω) = h t (canonSample (i : ℕ) ω) := hω i t
      rw [Pi.sub_apply,Pi.sub_apply,h₆,h₆]
    change x < abs _
    rw [h₅]
    exact h₄

variable {S : Type*} [MeasurableSpace S]

theorem empirical_norm_eq {n : ℕ} (x : Fin n → S) {g : S → ℝ} (hg : Measurable g) :
    (eLpNorm g 2 (empiricalMeasure x)).toReal = √((n : ℝ)⁻¹*∑ i, g (x i)^2) := by
  rw [eLpNorm_two_empiricalMeasure x hg,← ENNReal.toReal_rpow,Real.sqrt_eq_rpow,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_sum fun i _ => ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top]
  have h (i : Fin n) : (‖g (x i)‖ₑ^(2 : ℝ)).toReal = g (x i)^2 := by
    rw [← ENNReal.toReal_rpow,toReal_eNorm,Real.rpow_ofNat,Real.norm_eq_abs,sq_abs]
  simp only [h]

theorem toReal_eLpNorm_two_lt_eLpNorm_two_iff {n : ℕ} (hn : 0 < n) (x : Fin n → S) {F h : S → ℝ}
    (hF : Measurable F) (hh : Measurable h) {u : ℝ} (hu : 0 ≤ u) :
    ((u*(eLpNorm F 2 (empiricalMeasure x)).toReal).toNNReal : ℝ≥0∞) < eLpNorm h 2 (empiricalMeasure x) ↔ u^2*∑ i, F (x i)^2 < ∑ i, h (x i)^2 := by
  have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  change ENNReal.ofReal _ < _ ↔ _
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (eLpNorm_empiricalMeasure_ne_top x hh),
      empirical_norm_eq x hF,empirical_norm_eq x hh,Real.lt_sqrt
        (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  have h₁ : u^2*((n : ℝ)⁻¹*∑ i, F (x i)^2) = (n : ℝ)⁻¹*(u^2*∑ i, F (x i)^2) := by ring
  rw [h₁]
  exact mul_lt_mul_iff_right₀ hn'

/-- Strict inequalities between second moments hold for some sample. -/
theorem exists_sample (μ : Measure S) [IsProbabilityMeasure μ] {K : Type*} [Finite K] {F : S → ℝ} {h : K → S → ℝ} (hF : Measurable F) (hh : ∀ k, Measurable (h k)) (iF : Integrable (fun x => F x^2) μ) (ih : ∀ k, Integrable (fun x => h k x^2) μ)
    {u : ℝ} (h₀ : 0 < ∫ x, F x^2 ∂μ) (h₁ : ∀ k, u^2*∫ x, F x^2 ∂μ < ∫ x, h k x^2 ∂μ) :
    ∃ (n : ℕ) (_ : 0 < n) (y : Fin n → S), 0 < ∑ i, F (y i)^2 ∧ ∀ k, u^2*∑ i, F (y i)^2 < ∑ i, h k (y i)^2 := by
  have a₁ := ae_tendsto_average μ (hF.pow_const 2) iF
  have a₂ := ae_all_iff.mpr fun k => ae_tendsto_average μ ((hh k).pow_const 2) (ih k)
  obtain ⟨ω,b₁,b₂⟩ := (a₁.and a₂).exists
  have c₁ := b₁.eventually (lt_mem_nhds h₀)
  have c₂ : ∀ᶠ n : ℕ in atTop, ∀ k, u^2*((∑ i ∈ Finset.range n, F (ω i)^2)/n) < (∑ i ∈ Finset.range n, h k (ω i)^2)/n := eventually_all.mpr fun k => (b₁.const_mul (u^2)).eventually_lt (b₂ k) (h₁ k)
  obtain ⟨n,d₁,d₂,hn⟩ := (c₁.and (c₂.and (eventually_gt_atTop 0))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨n,hn,fun i => ω i,?_,fun k => ?_⟩
  · rw [← Finset.sum_range fun i => F (ω i)^2]
    exact (div_pos_iff_of_pos_right hn').mp d₁
  · have h₂ := d₂ k
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hn'] at h₂
    rw [← Finset.sum_range fun i => F (ω i)^2,← Finset.sum_range fun i => h k (ω i)^2]
    exact h₂

/-- The root of the integrated square of the envelope. The value is zero if the square is not integrable. -/
def rootMean (F : S → ℝ) (P : ProbabilityMeasure S) : ℝ := √(cutMean (fun x => F x^2) (fun x => F x^2) P)

variable {T : Type*} {f : T → S → ℝ} {F : S → ℝ}

theorem square_memLp (hF : Measurable F) {P : ProbabilityMeasure S} (hP : Integrable (fun x => F x^2) (P : Measure S)) : MemLp F 2 (P : Measure S) := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hP

theorem square_integral_le {h : S → ℝ} {P : ProbabilityMeasure S} (hh : MemLp h 2 (P : Measure S)) : (∫ x, h x ∂(P : Measure S))^2 ≤ ∫ x, h x^2 ∂(P : Measure S) := by
  have h₁ := variance_nonneg h (P : Measure S)
  rw [variance_eq_sub hh] at h₁
  simpa using h₁

theorem abs_cut_le_root (hF : Measurable F) {h : S → ℝ} (hh : Measurable h) (hb : ∀ x, abs (h x) ≤ F x) (P : ProbabilityMeasure S) : abs (cutMean (fun x => F x^2) h P) ≤ rootMean F P := by
  unfold rootMean
  by_cases hP : Integrable (fun x => F x^2) (P : Measure S)
  · rw [cutMean_eq_atMeasure hP,cutMean_eq_atMeasure hP]
    have h₁ : MemLp h 2 (P : Measure S) := (square_memLp hF hP).of_le hh.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      exact (hb x).trans (le_abs_self _))
    refine Real.abs_le_sqrt ((square_integral_le h₁).trans (integral_mono h₁.integrable_sq hP fun x => ?_))
    exact sq_le_sq' (abs_le.mp (hb x)).1 (abs_le.mp (hb x)).2
  · rw [cutMean_eq_zero hP,cutMean_eq_zero hP,abs_zero,Real.sqrt_zero]

/-- A finite separated part of the integrals gives a separated part of the class. -/
theorem exists_eLpNorm_two_ne_zero (hF : Measurable F) (hm : ∀ t, Measurable (f t))
    (hb : ∀ t x, abs (f t x) ≤ F x) {n : ℕ} (hn : 0 < n) (y : Fin n → ProbabilityMeasure S)
      (hy : eLpNorm (rootMean F) 2 (empiricalMeasure y) ≠ 0) {u : ℝ} (hu : 0 ≤ u) {m : ℕ}
        (c : Fin m → T)
    (hc : ∀ i j, i ≠ j → ((u*(eLpNorm (rootMean F) 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) < eLpNorm (cutMean (fun x => F x^2) (f (c i))-cutMean (fun x => F x^2) (f (c j))) 2 (empiricalMeasure y)) :
    ∃ (k : ℕ) (z : Fin k → S), eLpNorm F 2 (empiricalMeasure z) ≠ 0 ∧ ∀ i j, i ≠ j → ((u*(eLpNorm F 2 (empiricalMeasure z)).toReal).toNNReal : ℝ≥0∞) < eLpNorm (f (c i)-f (c j)) 2 (empiricalMeasure z) := by
  classical
  have hF₂ : Measurable fun x => F x^2 := hF.pow_const 2
  have hR : Measurable (rootMean F) := (measurable_cutMean hF₂ hF₂).sqrt
  have hφ (t : T) : Measurable (cutMean (fun x => F x^2) (f t)) := measurable_cutMean hF₂ (hm t)
  let I := {i : Fin n // Integrable (fun x => F x^2) (y i : Measure S)}
  have hR₂ (P : ProbabilityMeasure S) : rootMean F P^2 = cutMean (fun x => F x^2) (fun x => F x^2) P := Real.sq_sqrt (cutMean_nonneg (fun x => sq_nonneg _) P)
  have hs (g : Fin n → ℝ) (hg : ∀ i, ¬Integrable (fun x => F x^2) (y i : Measure S) → g i = 0) : ∑ i, g i = ∑ i : I, g i := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => Integrable (fun x => F x^2) (y i : Measure S)) (fun i => by simp) g]
    exact (Finset.sum_filter_of_ne fun i _ h => not_not.mp fun h₁ => h (hg i h₁)).symm
  have e₁ : ∑ i, rootMean F (y i)^2 = ∑ i : I, ∫ x, F x^2 ∂(y i : Measure S) := by
    rw [hs _ fun i hi => by rw [hR₂,cutMean_eq_zero hi]]
    exact Finset.sum_congr rfl fun i _ => by rw [hR₂,cutMean_eq_atMeasure i.2]; rfl
  have hpos : 0 < ∑ i : I, ∫ x, F x^2 ∂(y i : Measure S) := by
    rw [← e₁]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h => hy ?_
    have h₁ := empirical_norm_eq y hR
    rw [← h,mul_zero,Real.sqrt_zero] at h₁
    exact ((ENNReal.toReal_eq_zero_iff _).mp h₁).resolve_right (eLpNorm_empiricalMeasure_ne_top y hR)
  have hI : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hpos
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have hw : ∀ _ : I, 0 ≤ N⁻¹ := fun _ => by positivity
  have hw₁ : ∑ _ : I, N⁻¹ = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hN.ne'
  let μ : ProbabilityMeasure S := mixture (fun _ : I => N⁻¹,fun i : I => y i)
  have hμ : (μ : Measure S) = ∑ i : I, ENNReal.ofReal N⁻¹ • (y i : Measure S) := mixture_coe hw hw₁ _
  have iμ {g : S → ℝ} (hg : ∀ i : I, Integrable g (y i : Measure S)) : Integrable g (μ : Measure S) := by
    rw [hμ]
    exact integrable_finsetSum_measure.mpr fun i _ => (hg i).smul_measure ENNReal.ofReal_ne_top
  have vμ {g : S → ℝ} (hg : ∀ i : I, Integrable g (y i : Measure S)) : ∫ x, g x ∂(μ : Measure S) = N⁻¹*∑ i : I, ∫ x, g x ∂(y i : Measure S) := by
    rw [hμ,integral_finsetSum_measure fun i _ => (hg i).smul_measure ENNReal.ofReal_ne_top,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  have hl (i : I) (t : T) : MemLp (f t) 2 (y i : Measure S) := (square_memLp hF i.2).of_le (hm t).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (hb t x).trans (le_abs_self _))
  let K := {p : Fin m × Fin m // p.1 ≠ p.2}
  have hK (p : K) (i : I) : Integrable (fun x => (f (c p.1.1) x-f (c p.1.2) x)^2) (y i : Measure S) := ((hl i _).sub (hl i _)).integrable_sq
  have hk (p : K) : u^2*∫ x, F x^2 ∂(μ : Measure S) < ∫ x, (f (c p.1.1) x-f (c p.1.2) x)^2 ∂(μ : Measure S) := by
    rw [vμ fun i => i.2,vμ (hK p)]
    have h₁ :=
        (toReal_eLpNorm_two_lt_eLpNorm_two_iff hn y hR ((hφ _).sub (hφ _)) hu).mp
          (hc p.1.1 p.1.2 p.2)
    rw [e₁,hs _ fun i hi
        => by rw [Pi.sub_apply,cutMean_eq_zero hi,cutMean_eq_zero hi,sub_zero,zero_pow two_ne_zero]]
          at h₁
    have h₂ : ∑ i : I, (cutMean (fun x => F x^2) (f (c p.1.1))-cutMean (fun x => F x^2) (f (c p.1.2))) (y i)^2 ≤ ∑ i : I, ∫ x, (f (c p.1.1) x-f (c p.1.2) x)^2 ∂(y i : Measure S) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.sub_apply,cutMean_eq_atMeasure i.2,cutMean_eq_atMeasure i.2]
      have h₃ := square_integral_le ((hl i (c p.1.1)).sub (hl i (c p.1.2)))
      have h₄ : ∫ x, (f (c p.1.1)-f (c p.1.2)) x ∂(y i : Measure S) = atMeasure (f (c p.1.1)) (y i)-atMeasure (f (c p.1.2)) (y i) := integral_sub ((hl i _).integrable one_le_two) ((hl i _).integrable one_le_two)
      rw [h₄] at h₃
      exact h₃
    have h₃ := mul_lt_mul_of_pos_left (h₁.trans_le h₂) (inv_pos.mpr hN)
    calc _ = N⁻¹*(u^2*∑ i : I, ∫ x, F x^2 ∂(y i : Measure S)) := by ring
      _ < _ := h₃
  have hk₀ : 0 < ∫ x, F x^2 ∂(μ : Measure S) := by
    rw [vμ fun i => i.2]
    exact mul_pos (inv_pos.mpr hN) hpos
  obtain ⟨k,hk₁,z,h₁,h₂⟩ := exists_sample (μ : Measure S) (h := fun (p : K) x => f (c p.1.1) x-f (c p.1.2) x) hF (fun p => (hm _).sub (hm _)) (iμ fun i => i.2) (fun p => iμ (hK p)) hk₀ hk
  refine ⟨k,z,fun h => ?_,fun i j hij => ?_⟩
  · have h₃ := empirical_norm_eq z hF
    rw [h,ENNReal.toReal_zero] at h₃
    have h₄ : 0 < √((k : ℝ)⁻¹*∑ i, F (z i)^2) := Real.sqrt_pos.mpr (mul_pos (by positivity) h₁)
    exact h₄.ne h₃
  · exact (toReal_eLpNorm_two_lt_eLpNorm_two_iff hk₁ z hF ((hm _).sub (hm _)) hu).mpr
      (h₂ ⟨(i,j),hij⟩)

/-- The uniform entropy does not increase. -/
theorem process_entropy_le (hF : Measurable F) (hm : ∀ t, Measurable (f t))
    (hb : ∀ t x, abs (f t x) ≤ F x) {u : ℝ} (hu : 0 ≤ u) :
    uniformEntropyIntegrand (range fun t => cutMean (fun x => F x^2) (f t)) (rootMean F) u ≤ uniformEntropyIntegrand (range f) F u := by
  classical
  refine iSup_le fun n => iSup_le fun y => iSup_le fun hy => ?_
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => hy (by subst h; rw [empiricalMeasure_zero,eLpNorm_measure_zero])
  let D := lpPackingNumber 2 (empiricalMeasure y) ((u*(eLpNorm (rootMean F) 2 (empiricalMeasure y)).toReal).toNNReal : ℝ≥0∞) (range fun t => cutMean (fun x => F x^2) (f t))
  have key (m : ℕ) (h : ((m+1 : ℕ) : ℕ∞) ≤ D) : youngInv (psiExp 2) (((m+1 : ℕ) : ℕ∞) : ℝ≥0∞) ≤ uniformEntropyIntegrand (range f) F u := by
    obtain ⟨A,hA,hA₁,hA₂⟩ := exists_finset_separated_card_eq_of_le_lpPackingNumber h
    let e : Fin (m+1) ≃ A := (A.equivFinOfCardEq hA₂).symm
    choose c hc using fun i => hA (e i).2
    obtain ⟨k,z,hz,h₁⟩ := exists_eLpNorm_two_ne_zero hF hm hb hn y hy hu c fun i j hij => by
      beta_reduce at hc
      rw [hc,hc]
      exact hA₁ (e i).2 (e j).2 fun h => hij (e.injective (Subtype.ext h))
    have h₂ : Function.Injective fun i => f (c i) := fun i j hij => by
      by_contra h₃
      have h₄ := h₁ i j h₃
      beta_reduce at hij
      rw [hij,sub_self,eLpNorm_zero] at h₄
      exact not_lt_zero h₄
    refine le_iSup_of_le k (le_iSup_of_le z (le_iSup_of_le hz (youngInv_mono _ (ENat.toENNReal_le.mpr ?_))))
    refine le_iSup₂_of_le (range fun i => f (c i)) (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩) (le_iSup_of_le ?_ ?_)
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
      exact h₁ i j fun h => hij (by rw [h])
    · rw [← image_univ,h₂.encard_image,encard_univ,ENat.card_eq_coe_fintype_card,Fintype.card_fin]
  change youngInv (psiExp 2) (D : ℝ≥0∞) ≤ _
  by_cases hD : D = ⊤
  · rw [hD,ENat.toENNReal_top]
    refine le_top.trans (iSup_youngInv_psiExp_two_natCast.symm.le.trans (iSup_le fun M => ?_))
    refine (youngInv_mono _ ?_).trans (key M (by rw [hD]; exact le_top))
    rw [ENat.toENNReal_coe]
    exact_mod_cast Nat.le_succ M
  · obtain ⟨M,hM⟩ := ENat.ne_top_iff_exists.mp hD
    rw [← hM]
    cases M with
    | zero =>
      obtain ⟨k,z,hz,-⟩ :=
          exists_eLpNorm_two_ne_zero hF hm hb hn y hy hu (Fin.elim0 : Fin 0 → T) fun i => i.elim0
      refine le_iSup_of_le k (le_iSup_of_le z (le_iSup_of_le hz (youngInv_mono _ ?_)))
      simp
    | succ M => exact key M hM.le

theorem rootMean_memLp {G : Measure S} [IsProbabilityMeasure G] (s : StickParameters) (hF : Measurable F) (hG : MemLp F 2 G) : MemLp (rootMean F) 2 (s.law G) := by
  have hF₂ : Measurable fun x => F x^2 := hF.pow_const 2
  have hR : Measurable (rootMean F) := (measurable_cutMean hF₂ hF₂).sqrt
  refine (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mpr ?_
  have h₁ : (fun P => rootMean F P^2) = cutMean (fun x => F x^2) (fun x => F x^2) := funext fun P => Real.sq_sqrt (cutMean_nonneg (fun x => sq_nonneg _) P)
  rw [h₁]
  have h₂ := process_integrable s G hG.integrable_sq
  have h₃ : ∫⁻ P, ‖cutMean (fun x => F x^2) (fun x => F x^2) P‖ₑ ∂s.law G ≤ ∫⁻ x, ‖F x^2‖ₑ ∂G := by
    refine (lintegral_mono fun P => ?_).trans (process_lintegral (s := s) (G := G) hF₂.eNorm).le
    by_cases hP : Integrable (fun x => F x^2) (P : Measure S)
    · rw [cutMean_eq_atMeasure hP]
      exact eNorm_integral_le_lintegral_eNorm _
    · rw [cutMean_eq_zero hP,eNorm_zero]
      exact zero_le
  exact ⟨(measurable_cutMean hF₂ hF₂).aestronglyMeasurable,h₃.trans_lt hG.integrable_sq.2⟩

theorem isPointwiseMeasurable_range_cutMean (hF : Measurable F) (hb : ∀ t x, abs (f t x) ≤ F x)
    (h : IsPointwiseMeasurable (range f)) :
      IsPointwiseMeasurable (range fun t => cutMean (fun x => F x^2) (f t)) := by
  obtain ⟨hm,H,hH,hc,ha⟩ := h
  have hF₂ : Measurable fun x => F x^2 := hF.pow_const 2
  refine ⟨?_,(fun g => cutMean (fun x => F x^2) g) '' H,?_,hc.image _,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact measurable_cutMean hF₂ (hm _ ⟨t,rfl⟩)
  · rintro _ ⟨g,hg,rfl⟩
    obtain ⟨t,rfl⟩ := hH hg
    exact ⟨t,rfl⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨g,hg,hl⟩ := ha (f t) ⟨t,rfl⟩
    refine ⟨fun m => cutMean (fun x => F x^2) (g m),fun m => ⟨_,hg m,rfl⟩,fun P => ?_⟩
    by_cases hP : Integrable (fun x => F x^2) (P : Measure S)
    · simp only [cutMean_eq_atMeasure hP]
      refine tendsto_integral_of_dominated_convergence F (fun m => (hm _ (hH (hg m))).aestronglyMeasurable) ((square_memLp hF hP).integrable one_le_two) (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ hl)
      obtain ⟨u,hu⟩ := hH (hg m)
      rw [← hu]
      exact hb u x
    · simp only [cutMean_eq_zero hP]
      exact tendsto_const_nhds

/-- A pointwise measurable class with a finite uniform entropy integral, and a measurable envelope that is square integrable under both laws, satisfies the conditions of the theorem. -/
theorem donskerPair_entropy {G P₀ : Measure S} [IsProbabilityMeasure G] [IsProbabilityMeasure P₀]
    [Nonempty T] {s : StickParameters} (hf : Envelope F f G) (hP : MemLp F 2 P₀)
      (hc : IsPointwiseMeasurable (range f)) {δ : ℝ} (hδ : 0 < δ)
    (hJ : ∫⁻ u in Ioc (0 : ℝ) δ, uniformEntropyIntegrand (range f) F u ≠ ⊤) : DonskerPair s G P₀ F f := by
  have hF := hf.envelope_measurable
  have hF₂ : Measurable fun x => F x^2 := hF.pow_const 2
  have hb : ∀ g ∈ range f, ∀ x, abs (g x) ≤ F x := by rintro _ ⟨t,rfl⟩; exact hf.bound t
  have hm : ∀ g ∈ range f, Measurable g := by rintro _ ⟨t,rfl⟩; exact hf.measurable t
  refine ⟨hf,hP,?_,fun _ => ?_⟩
  · obtain ⟨H,hH⟩ := hc.exists_isPointwiseSeparable hb hP
    exact isDonsker_of_uniformEntropy hm hF hb hP (tendsto_uniformEntropyIntegral_of_integrand hδ hJ) hH
  · have b₁ : ∀ g ∈ range fun t => cutMean (fun x => F x^2) (f t), ∀ P, abs (g P) ≤ rootMean F P := by rintro _ ⟨t,rfl⟩; exact abs_cut_le_root hF (hf.measurable t) (hf.bound t)
    have b₂ : ∀ g ∈ range fun t => cutMean (fun x => F x^2) (f t), Measurable g := by rintro _ ⟨t,rfl⟩; exact measurable_cutMean hF₂ (hf.measurable t)
    have b₃ : MemLp (rootMean F) 2 (baseLaw s G) := rootMean_memLp _ hF hf.square
    have b₄ : ∫⁻ u in Ioc (0 : ℝ) δ, uniformEntropyIntegrand (range fun t => cutMean (fun x => F x^2) (f t)) (rootMean F) u ≠ ⊤ :=
      ne_top_of_le_ne_top hJ
        (setLIntegral_mono' measurableSet_Ioc fun u hu => process_entropy_le hF hf.measurable
          hf.bound hu.1.le)
    obtain ⟨H,hH⟩ :=
        (isPointwiseMeasurable_range_cutMean hF hf.bound hc).exists_isPointwiseSeparable b₁ b₃
    have h₁ := isDonskerL2_of_uniformEntropy b₂ (measurable_cutMean hF₂ hF₂).sqrt b₁ b₃ (tendsto_uniformEntropyIntegral_of_integrand hδ b₄) hH
    have h₂ : ∀ᵐ P : ProbabilityMeasure S ∂baseLaw s G, ∀ t, cutMean (fun x => F x^2) (f t) P = cutMean F (f t) P := by
      filter_upwards [process_integrable (withConcentration s s.discount) G hf.square.integrable_sq] with P h₃ t
      rw [cutMean_eq_atMeasure h₃,cutMean_eq_atMeasure ((square_memLp hF h₃).integrable one_le_two)]
    exact (donsker_congr h₂ h₁).isDonsker
        (by rintro _ ⟨t,rfl⟩; exact measurable_cutMean hF (hf.measurable t))
          ((hf.memLp_cutMean _).integrable one_le_two)
            (by rintro _ ⟨t,rfl⟩; exact abs_cutMean_le (hf.bound t))

end NonparametricBayes.PosteriorArray
end
