/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.PitmanYorPosterior
public import NonparametricBayes.SpeciesSampling.RandomMeasureMoments

/-! # The first observation from a Pitman–Yor process, and a recursion for moments
Used for the last assertion of GV (2017), Proposition 14.35, p. 467. The joint law of a Pitman–Yor process and one observation is described by a break, a location, and a new process. This gives a recursion for the moments of integrals. The center measure can have atoms.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical
open NonparametricBayes.RandomMoments (total measurable_total)
namespace NonparametricBayes.SpeciesSampling

variable {S : Type*} [MeasurableSpace S]

/-- A new first location does not change the law of the locations. -/
theorem refresh_locations_eq (G : Measure S) [IsProbabilityMeasure G] {H : (ℕ → S) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ θ, H θ ∂locations G = ∫⁻ y, ∫⁻ θ, H (Function.update θ 0 y) ∂locations G ∂G := by
  have hm : Measurable fun p : S × (ℕ → S) => Function.update p.2 0 p.1 := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i = 0
    · subst hi
      simpa using measurable_fst
    · have h : Measurable fun p : S × (ℕ → S) => p.2 i := (measurable_pi_apply i).comp measurable_snd
      simpa [hi] using h
  have h : (G.prod (locations G)).map (fun p : S × (ℕ → S) => Function.update p.2 0 p.1) = locations G := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have h₁ : (fun p : S × (ℕ → S) => Function.update p.2 0 p.1) ⁻¹' (Set.pi s t) = (if 0 ∈ s then t 0 else univ) ×ˢ Set.pi (s.erase 0) t := by
      ext p
      simp only [mem_preimage,Set.mem_pi,Set.mem_prod,Finset.mem_coe,Finset.mem_erase]
      constructor
      · intro h
        refine ⟨?_,fun i hi => by simpa [hi.1] using h i hi.2⟩
        split_ifs with h₀
        · simpa using h 0 h₀
        · trivial
      · intro h i hi
        by_cases h₀ : i = 0
        · subst h₀
          have h₂ := h.1
          rw [ite_eq_left hi] at h₂
          simpa using h₂
        · simpa [h₀] using h.2 i ⟨h₀,hi⟩
    rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i hi => ht i (Finset.mem_coe.mp hi)),h₁,Measure.prod_prod]
    change _*Measure.infinitePi (fun _ : ℕ => G) _ = _
    rw [Measure.infinitePi_pi (fun _ : ℕ => G) fun i hi => ht i (Finset.mem_of_mem_erase hi)]
    split_ifs with h₀
    · exact Finset.mul_prod_erase s (fun i => G (t i)) h₀
    · rw [measure_univ,one_mul,Finset.erase_eq_of_notMem h₀]
  have h₂ := lintegral_map (μ := G.prod (locations G)) hH hm
  rw [h] at h₂
  exact h₂.trans (lintegral_prod _ (hH.comp hm).aemeasurable)

/-- A random measure with one atom of mass `v` and the multiple `1-v` of another probability measure. -/
def oneStep (y : S) (p : ℝ × ProbabilityMeasure S) : ProbabilityMeasure S := headDraw (fun _ : Fin 1 => y) ((fun _ => p.1,1-p.1),p.2)

theorem measurable_oneStep (y : S) : Measurable (oneStep y) :=
  (measurable_headDraw _).comp (((Measurable.of_eval fun _ => measurable_fst).prodMk (measurable_const.sub measurable_fst)).prodMk measurable_snd)

theorem oneStep_coe (y : S) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (Q : ProbabilityMeasure S) : (oneStep y (v,Q) : Measure S) = ENNReal.ofReal v • Measure.dirac y+ENNReal.ofReal (1-v) • (Q : Measure S) := by
  have h₁ : headMeasure (fun _ : Fin 1 => y) ((fun _ => v,1-v),Q) = ENNReal.ofReal v • Measure.dirac y+ENNReal.ofReal (1-v) • (Q : Measure S) := by
    simp [headMeasure,atomicMass]
  unfold oneStep headDraw
  rw [orElse_coe,h₁]
  change headMeasure (fun _ : Fin 1 => y) ((fun _ => v,1-v),Q) univ = 1
  rw [h₁,add_apply,smul_apply,smul_apply,measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← ENNReal.ofReal_add hv.1 (sub_nonneg.mpr hv.2),add_sub_cancel,ENNReal.ofReal_one]

theorem breaks_advance_eq (s : StickParameters) : (fun i => beta_breaks s (1+i)) =
    beta_breaks (advance s 1) := by
  funext i
  have h : s.concentration+(((1+i : ℕ) : ℝ)+1)*s.discount = s.concentration+((1 : ℕ) : ℝ)*s.discount+((i : ℝ)+1)*s.discount := by push_cast; ring
  unfold beta_breaks
  rw [h]
  rfl

theorem headSticks_one (κ : Measure ℝ) [IsProbabilityMeasure κ] : (Measure.pi fun _ : Fin 1 => κ).map HeadSticks.headSticks = κ.map fun v => ((fun _ : Fin 1 => v),1-v) := by
  have h : (HeadSticks.headSticks : (Fin 1 → ℝ) → _) = (fun v : ℝ => ((fun _ : Fin 1 => v),1-v)) ∘ fun u => u 0 := by
    funext u
    refine Prod.ext (funext fun j => ?_) ?_
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      change (∏ i ∈ Finset.Iio (0 : Fin 1), (1-u i))*u 0 = u 0
      have h₀ : Finset.Iio (0 : Fin 1) = ∅ := rfl
      rw [h₀,Finset.prod_empty,one_mul]
    · change ∏ i, (1-u i) = 1-u 0
      simp
  have hm : Measurable fun v : ℝ => ((fun _ : Fin 1 => v),1-v) := (Measurable.of_eval fun _ => measurable_id).prodMk (measurable_const.sub measurable_id)
  rw [h,← Measure.map_map hm (measurable_pi_apply 0),(measurePreserving_eval (fun _ : Fin 1 => κ) 0).map_eq]

/-- The joint law of a Pitman–Yor process and one observation. The observation has the center law, and the process has an atom at the observation. -/
theorem first_pick_eq (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G]
    {F : ProbabilityMeasure S × S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ P, ∫⁻ x, F (P,x) ∂(P : Measure S) ∂s.law G =
      ∫⁻ y, ∫⁻ v, ∫⁻ Q, F (oneStep y (v,Q),y) ∂(advance s 1).law G ∂betaMeasure (1-s.discount) (s.concentration+s.discount) ∂G := by
  have hF₁ : Measurable fun p : ProbabilityMeasure S × (Fin 1 → S) => F (p.1,p.2 0) := hF.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hm : Measurable fun P : ProbabilityMeasure S => ∫⁻ x, F (P,x) ∂(P : Measure S) := hF.lintegral_kernel_prod_right' (κ := sampleOnce S)
  have hj := species_joint_eq (pitmanYorWeights_swapInvariant s) (ae_tsum_eq_one s) G hF₁
  have hpi (P : ProbabilityMeasure S) : ∫⁻ x : Fin 1 → S, F (P,x 0) ∂(Measure.pi fun _ : Fin 1 => (P : Measure S)) = ∫⁻ x, F (P,x) ∂(P : Measure S) :=
    (measurePreserving_eval (fun _ : Fin 1 => (P : Measure S)) 0).lintegral_comp (hF.comp measurable_prodMk_left)
  simp only [hpi] at hj
  have hc (c : Fin 1 → ℕ) (h : c ≠ fun _ => 0) : ¬IsPath c := by
    intro h₁
    refine h (funext fun i => ?_)
    have hi : i = Fin.last 0 := Subsingleton.elim _ _
    subst hi
    exact Nat.le_zero.mp (h₁.2.trans_eq (by simp [height]))
  rw [law_eq_speciesLaw]
  unfold speciesLaw
  rw [lintegral_map hm measurable_draw,hj,tsum_eq_single (fun _ => 0) fun c h => by simp [pathWeight_eq_zero _ _ (hc c h)]]
  have hw : ∀ᵐ z ∂(pitmanYorWeights s).prod (locations G), pathWeight id z.1 (fun _ : Fin 1 => 0)*F (draw z,z.2 0) = F (draw z,z.2 0) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_tsum_eq_one s)] with z hz
    have h : pathWeight id z.1 (fun _ : Fin 1 => 0) = 1 := by simpa [pathWeight,height,tailMass] using hz
    rw [h,one_mul]
  refine (lintegral_congr_ae hw).trans ?_
  have hd : Measurable fun z : (ℕ → ℝ≥0∞) × (ℕ → S) => F (draw z,z.2 0) := hF.comp (measurable_draw.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  rw [lintegral_prod_symm _ hd.aemeasurable,refresh_locations_eq G hd.lintegral_prod_left']
  refine lintegral_congr fun y => ?_
  have hup : Measurable fun θ : ℕ → S => Function.update θ 0 y := (measurable_update' (a := 0)).comp (measurable_id.prodMk measurable_const)
  have hd₁ : Measurable fun z : (ℕ → ℝ≥0∞) × (ℕ → S) => F (draw (z.1,Function.update z.2 0 y),y) :=
    hF.comp ((measurable_draw.comp (measurable_fst.prodMk (hup.comp measurable_snd))).prodMk measurable_const)
  simp only [Function.update_self]
  have hs : Measurable (Function.uncurry fun (θ : ℕ → S) (w : ℕ → ℝ≥0∞) => F (draw (w,Function.update θ 0 y),y)) := hd₁.comp measurable_swap
  rw [lintegral_lintegral_swap hs.aemeasurable]
  have hf : Measurable fun P : ProbabilityMeasure S => F (P,y) := hF.comp (measurable_id.prodMk measurable_const)
  have ht : ∀ᵐ v ∂Measure.infinitePi fun i => beta_breaks s (1+i), ∑' i, stickMass v i = 1 := by
    rw [breaks_advance_eq]
    exact ae_beta_breaks_total_eq_one _
  have h := lintegral_split (beta_breaks_mem s) 1 ht G (fun _ : Fin 1 => y) (g := fun θ => Function.update θ 0 y) hup
    (fun θ j => by have hj : j = 0 := Subsingleton.elim _ _; subst hj; simp) (fun θ i => by simp) hf
  refine h.trans ?_
  have hb : beta_breaks s 0 = betaMeasure (1-s.discount) (s.concentration+s.discount) := by unfold beta_breaks; norm_num
  have hpb : IsProbabilityMeasure (betaMeasure (1-s.discount) (s.concentration+s.discount)) := hb ▸ inferInstance
  have hκ : (fun j : Fin 1 => beta_breaks s j) = fun _ => betaMeasure (1-s.discount) (s.concentration+s.discount) := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact hb
  have hm₁ : Measurable fun v : ℝ => ((fun _ : Fin 1 => v),1-v) := (Measurable.of_eval fun _ => measurable_id).prodMk (measurable_const.sub measurable_id)
  have hg : Measurable fun p : ((Fin 1 → ℝ) × ℝ) × ProbabilityMeasure S => F (headDraw (fun _ : Fin 1 => y) p,y) := hf.comp (measurable_headDraw _)
  rw [breaks_advance_eq,hκ,headSticks_one,lintegral_prod _ hg.aemeasurable,
      lintegral_map hg.lintegral_prod_right' hm₁,law_eq_speciesLaw]
  rfl

theorem total_oneStep {h : S → ℝ≥0∞} (hh : Measurable h) (y : S) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (Q : ProbabilityMeasure S) :
    total h (oneStep y (v,Q)) = ENNReal.ofReal v*h y+ENNReal.ofReal (1-v)*total h Q := by
  unfold total
  rw [oneStep_coe y hv,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,lintegral_dirac' _ hh]
  rfl

/-- The recursion for the moments of an integral. -/
theorem moment_succ_eq (s : StickParameters) (G : Measure S) [IsProbabilityMeasure G] {h : S → ℝ≥0∞}
    (hh : Measurable h) (n : ℕ) :
    ∫⁻ P, total h P^(n+1) ∂s.law G = ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ≥0∞)*
      (ENNReal.ofReal (beta (1-s.discount+j) (s.concentration+s.discount+(n-j : ℕ))/beta (1-s.discount) (s.concentration+s.discount))*
        ((∫⁻ y, h y^(j+1) ∂G)*∫⁻ Q, total h Q^(n-j) ∂(advance s 1).law G)) := by
  have hb : 0 < s.concentration+s.discount := by linarith [s.lower]
  have ha : 0 < 1-s.discount := sub_pos.mpr s.range.2
  have hpb := isProbabilityMeasureBeta ha hb
  have hL := measurable_total hh
  have hF : Measurable fun p : ProbabilityMeasure S × S => total h p.1^n*h p.2 := ((hL.comp measurable_fst).pow_const n).mul (hh.comp measurable_snd)
  have h₁ (P : ProbabilityMeasure S) : ∫⁻ x, total h P^n*h x ∂(P : Measure S) = total h P^(n+1) := by
    rw [lintegral_const_mul _ hh,pow_succ]
    rfl
  have h₂ := first_pick_eq s G hF
  simp only [h₁] at h₂
  rw [h₂]
  let c (j : ℕ) : ℝ≥0∞ := ∫⁻ Q, total h Q^(n-j) ∂(advance s 1).law G
  have h₃ (y : S) : ∀ᵐ v ∂betaMeasure (1-s.discount) (s.concentration+s.discount), ∫⁻ Q, total h (oneStep y (v,Q))^n*h y ∂(advance s 1).law G =
      ∑ j ∈ Finset.range (n+1), ENNReal.ofReal v^j*ENNReal.ofReal (1-v)^(n-j)*((n.choose j : ℝ≥0∞)*(h y^(j+1)*c j)) := by
    filter_upwards [ae_beta_open_interval_mem_Ioo (1-s.discount) (s.concentration+s.discount)]
      with v hv
    have h₄ (Q : ProbabilityMeasure S) : total h (oneStep y (v,Q))^n*h y = ∑ j ∈ Finset.range (n+1), ENNReal.ofReal v^j*ENNReal.ofReal (1-v)^(n-j)*((n.choose j : ℝ≥0∞)*(h y^(j+1)))*total h Q^(n-j) := by
      rw [total_oneStep hh y (Ioo_subset_Icc_self hv),add_pow,Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow,mul_pow]
      ring
    simp only [h₄]
    rw [lintegral_finsetSum _ fun j _ => (hL.pow_const _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_const_mul _ (hL.pow_const _)]
    simp only [c]
    ring
  have h₅ (j : ℕ) : Measurable fun v : ℝ => ENNReal.ofReal v^j*ENNReal.ofReal (1-v)^(n-j) :=
    (measurable_id.ennreal_ofReal.pow_const _).mul ((measurable_const.sub measurable_id).ennreal_ofReal.pow_const _)
  have h₆ (j : ℕ) : ∫⁻ v, ENNReal.ofReal v^j*ENNReal.ofReal (1-v)^(n-j) ∂betaMeasure (1-s.discount) (s.concentration+s.discount) =
      ENNReal.ofReal (beta (1-s.discount+j) (s.concentration+s.discount+(n-j : ℕ))/beta (1-s.discount) (s.concentration+s.discount)) := by
    have h₇ := lintegral_betaMeasure_eq_ofReal_beta ha hb j (n-j) (g := fun _ => 1) measurable_const
    have h₈ := isProbabilityMeasureBeta (α := 1-s.discount+j) (β := s.concentration+s.discount+(n-j : ℕ)) (by positivity) (by positivity)
    simpa using h₇
  have h₇ (y : S) : ∫⁻ v, ∫⁻ Q, total h (oneStep y (v,Q))^n*h y ∂(advance s 1).law G ∂betaMeasure (1-s.discount) (s.concentration+s.discount) =
      ∑ j ∈ Finset.range (n+1), ENNReal.ofReal (beta (1-s.discount+j) (s.concentration+s.discount+(n-j : ℕ))/beta (1-s.discount) (s.concentration+s.discount))*((n.choose j : ℝ≥0∞)*c j)*h y^(j+1) := by
    rw [lintegral_congr_ae (h₃ y),lintegral_finsetSum _ fun j _ => (h₅ j).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_mul_const _ (h₅ j),h₆]
    ring
  simp only [h₇]
  rw [lintegral_finsetSum _ fun j _ => (hh.pow_const _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_const_mul _ (hh.pow_const _)]
  simp only [c]
  ring

end NonparametricBayes.SpeciesSampling
