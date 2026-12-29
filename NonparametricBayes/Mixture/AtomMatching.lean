/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.PosteriorWeight
public import NonparametricBayes.Contraction.TransportDistance

/-! # The contraction rate of the mixing measure
Used for Ascolani (2026), arXiv:2606.29109v1, Corollary 1, PDF p. 8. Under the posterior, the first `K+1` atoms match the true atoms after a permutation, and the errors of the weights and of the locations are at most `n^(-1/2+γ)`. The Wasserstein distance of order one between the mixing measure and the true one has the same bound.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes.AtomMatching
open StickMixture AtomicMixture ProcessEvidence MixtureGeometry AtomMoves AtomSplit LogRate PosteriorWeight TransportDistance

section Transport
variable {Y : Type*} [MeasurableSpace Y]

/-- **A transport bound from matched atoms.** Two probability measures share the masses `v j` at the points `x j` and `y j`, and all costs between the other parts are at most `C`. -/
theorem transport_le {J : Type*} [Fintype J] {P Q : Measure Y} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {c : Y → Y → ℝ≥0∞} (hc : Measurable (Function.uncurry c))
      {v : J → ℝ≥0∞} {x y : J → Y} (hv : ∀ j, v j ≠ ∞)
    (hP : ∑ j, v j • Measure.dirac (x j) ≤ P) (hQ : ∑ j, v j • Measure.dirac (y j) ≤ Q) {S : Set Y} (hPS : ∀ᵐ u ∂P, u ∈ S) (hQS : ∀ᵐ u ∂Q, u ∈ S) {C : ℝ≥0∞} (hC : ∀ u ∈ S, ∀ u' ∈ S, c u u' ≤ C) :
    transport 1 c P Q ≤ ∑ j, v j*c (x j) (y j)+(1-∑ j, v j)*C := by
  set α := ∑ j, v j • Measure.dirac (x j) with hα
  set β := ∑ j, v j • Measure.dirac (y j) with hβ
  have hαu : α univ = ∑ j, v j := by simp [hα]
  have hβu : β univ = ∑ j, v j := by simp [hβ]
  have hs : ∑ j, v j ≠ ∞ := ENNReal.sum_ne_top.mpr fun j _ => hv j
  have : IsFiniteMeasure α := ⟨by rw [hαu]; exact hs.lt_top⟩
  have : IsFiniteMeasure β := ⟨by rw [hβu]; exact hs.lt_top⟩
  set r := 1-∑ j, v j with hr
  have hr₁ : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hP₁ : P-α+α = P := Measure.sub_add_cancel_of_le hP
  have hQ₁ : Q-β+β = Q := Measure.sub_add_cancel_of_le hQ
  have hPu : (P-α) univ = r := by rw [Measure.sub_apply MeasurableSet.univ hP,measure_univ,hαu]
  have hQu : (Q-β) univ = r := by rw [Measure.sub_apply MeasurableSet.univ hQ,measure_univ,hβu]
  have : IsFiniteMeasure (P-α) := ⟨by rw [hPu]; exact hr₁.lt_top⟩
  have : IsFiniteMeasure (Q-β) := ⟨by rw [hQu]; exact hr₁.lt_top⟩
  have hcancel (μ : Measure Y) (hμ : μ univ = r) : r⁻¹ • r • μ = μ := by
    rcases eq_or_ne r 0 with h₀ | h₀
    · rw [Measure.measure_univ_eq_zero.mp (hμ.trans h₀),smul_zero,smul_zero]
    · rw [smul_smul,ENNReal.inv_mul_cancel h₀ hr₁,one_smul]
  set γ := ∑ j, v j • Measure.dirac (x j,y j)+r⁻¹ • (P-α).prod (Q-β) with hγ
  have h₁ : γ.map Prod.fst = P := by
    rw [hγ,Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_fst_prod,hQu,hcancel _ hPu,Measure.map_finset_sum measurable_fst.aemeasurable]
    have e (j : J) : (v j • Measure.dirac (x j,y j)).map Prod.fst = v j • Measure.dirac (x j) := by rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_dirac' measurable_fst]
    rw [Finset.sum_congr rfl fun j _ => e j]
    rw [add_comm]
    exact hP₁
  have h₂ : γ.map Prod.snd = Q := by
    rw [hγ,Measure.map_add _ _ measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_snd_prod,hPu,hcancel _ hQu,Measure.map_finset_sum measurable_snd.aemeasurable]
    have e (j : J) : (v j • Measure.dirac (x j,y j)).map Prod.snd = v j • Measure.dirac (y j) := by rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_dirac' measurable_snd]
    rw [Finset.sum_congr rfl fun j _ => e j]
    rw [add_comm]
    exact hQ₁
  refine (TransportDistance.transport_le γ h₁ h₂).trans ?_
  simp only [ENNReal.rpow_one,div_one]
  have hc' : Measurable fun z : Y × Y => c z.1 z.2 := hc
  rw [hγ,lintegral_add_measure,lintegral_finsetSum_measure,lintegral_smul_measure]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) ?_
  · rw [lintegral_smul_measure,lintegral_dirac' _ hc',smul_eq_mul]
  · have h₃ : ∀ᵐ z ∂(P-α).prod (Q-β), c z.1 z.2 ≤ C := by
      have h₄ : ∀ᵐ u ∂(P-α), u ∈ S := (Measure.absolutelyContinuous_of_le (Measure.sub_le (μ := P) (ν := α))).ae_le hPS
      have h₅ : ∀ᵐ u ∂(Q-β), u ∈ S := (Measure.absolutelyContinuous_of_le (Measure.sub_le (μ := Q) (ν := β))).ae_le hQS
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₄,Measure.quasiMeasurePreserving_snd.ae h₅] with z hz hz'
      exact hC _ hz _ hz'
    refine (mul_le_mul_right ((lintegral_mono_ae h₃).trans (le_of_eq ?_)) _).trans (le_of_eq (b := r*C) ?_) (b := r⁻¹*(r*r*C))
    · rw [lintegral_const,← univ_prod_univ,Measure.prod_prod,hPu,hQu,mul_comm]
    · rcases eq_or_ne r 0 with h₀ | h₀
      · simp [h₀]
      · rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel h₀ hr₁,one_mul]
end Transport

universe v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The first atoms match the true atoms.** -/
theorem exists_matching {K : ℕ} {a : Fin (K+1) → E} {w : Fin (K+1) → ℝ} {δ e c : ℝ} {Θ : Set E} {z : ℕ → ℝ × E} (hz : Good Θ z) (hcl : Close (mixing z : Measure E) a w δ e) (hd : ∀ j k, j ≠ k → Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ)) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hR : remainder z (K+1) ≤ e) (hc : 0 < c) (hw : ∀ k, 4*c ≤ w k) (he : e ≤ c) :
    ∃ σ : Equiv.Perm (Fin (K+1)), ∀ k, ‖(z (σ k)).2-a k‖ ≤ 2*(K+1)/c*e ∧ abs (weight z (σ k)-w k) ≤ 2*e := by
  have he₀ : 0 ≤ e := measureReal_nonneg.trans hcl.outside
  obtain ⟨ι,hι⟩ := exists_pins hz hcl.mass hcl.mean hδ (Nat.succ_pos K) hR hc hw he
  have hinj : Function.Injective ι := fun j k hjk => by
    by_contra h
    exact Set.disjoint_left.mp (hd j k h) (hι j).1 (hjk ▸ (hι k).1)
  have hbij : Function.Bijective ι := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective ι hbij,fun k => ?_⟩
  rw [Equiv.ofBijective_apply]
  have h₀ (i : Fin (K+1)) (hi : i ≠ ι k) : (z i).2 ∉ Metric.ball (a k) δ := by
    obtain ⟨j,rfl⟩ := hbij.2 i
    exact fun h => Set.disjoint_left.mp (hd j k fun h₁ => hi (h₁ ▸ rfl)) (hι j).1 h
  obtain ⟨h₁,h₂,h₃⟩ := hι k
  constructor
  · have h₄ : part (a k) δ (K+1) z = weight z (ι k) • ((z (ι k)).2-a k) := by
      unfold part
      rw [Finset.sum_range (f := fun i => (Metric.ball (a k) δ).indicator (fun θ => weight z i • (θ-a k)) (z i).2),Finset.sum_eq_single (ι k) (fun i _ hi => indicator_of_notMem (h₀ i hi) _) fun h => (h (Finset.mem_univ _)).elim,indicator_of_mem h₁]
    have hK : (0 : ℝ) < (K+1 : ℕ) := by positivity
    have hpos : 0 < c/(K+1 : ℕ) := by positivity
    rw [h₄,norm_smul,Real.norm_of_nonneg (hpos.le.trans h₂)] at h₃
    have h₅ := (mul_le_mul_of_nonneg_right h₂ (norm_nonneg ((z (ι k)).2-a k))).trans h₃
    have h₆ : (1+δ)*e ≤ 2*e := mul_le_mul_of_nonneg_right (by linarith) he₀
    rw [div_mul_eq_mul_div,div_le_iff₀ hK] at h₅
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    push_cast at h₅
    nlinarith
  · have h₄ := sum_le_mass hz.series (Metric.isOpen_ball (x := a k) (ε := δ)).measurableSet (S := {(ι k : ℕ)}) fun i hi => by rw [Finset.mem_singleton.mp hi]; exact h₁
    rw [Finset.sum_singleton] at h₄
    have h₅ := mass_le_sum hz.series (Metric.isOpen_ball (x := a k) (ε := δ)).measurableSet (K+1)
    rw [sum_weight,sub_sub_cancel,Finset.sum_range (f := fun i => weight z i*(Metric.ball (a k) δ).indicator (1 : E → ℝ) (z i).2),
      Finset.sum_eq_single (ι k) (fun i _ hi => by rw [indicator_of_notMem (h₀ i hi),mul_zero]) fun h => (h (Finset.mem_univ _)).elim,indicator_of_mem h₁,Pi.one_apply,mul_one] at h₅
    have h₆ := abs_le.mp (hcl.mass k)
    exact abs_le.mpr ⟨by linarith [h₆.1],by linarith [h₆.2]⟩

/-- The transport distance from matched atoms. -/
theorem wasserstein_le {K : ℕ} {Q : Measure E} [IsProbabilityMeasure Q] {a : ℕ → E} {w : ℕ → ℝ}
    (hQ : Truth Q K w a) {Θ : Set E} (ha : ∀ k ≤ K, a k ∈ Θ) {C : ℝ} (hC₀ : 0 ≤ C)
      (hC : ∀ x ∈ Θ, ∀ y ∈ Θ, ‖x-y‖ ≤ C) {z : ℕ → ℝ × E} (hz : Good Θ z)
    {σ : Equiv.Perm (Fin (K+1))} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : ∀ k : Fin (K+1), ‖(z (σ k)).2-a k‖ ≤ s ∧ abs (weight z (σ k)-w k) ≤ t) :
    wasserstein 1 (mixing z : Measure E) Q ≤ ENNReal.ofReal (s+(K+1)*t*C) := by
  set v : Fin (K+1) → ℝ := fun k => min (weight z (σ k)) (w k) with hv
  have hw (k : Fin (K+1)) : 0 ≤ w k := (hQ.pos k (Nat.lt_succ_iff.mp k.2)).le
  have hv₀ (k : Fin (K+1)) : 0 ≤ v k := le_min (hz.series.nonneg _) (hw k)
  have hsum : ∑ k : Fin (K+1), w k = 1 := by rw [← hQ.total,Finset.sum_range]
  have hsv : ∑ k, v k ≤ 1 := hsum ▸ Finset.sum_le_sum fun k _ => min_le_right _ _
  have hP : ∑ k, ENNReal.ofReal (v k) • Measure.dirac (z (σ k)).2 ≤ (mixing z : Measure E) := by
    refine Measure.le_iff.mpr fun S hS => ?_
    rw [hz.series.eq,atomicSeries_apply _ _ hS,sum_apply]
    have h₁ := sum_le_tsum (f := fun i => ENNReal.ofReal (weight z i)*S.indicator (1 : E → ℝ≥0∞) (z i).2) (Finset.univ.map ⟨fun k : Fin (K+1) => (σ k : ℕ),fun i j hij => σ.injective (Fin.ext hij)⟩)
    rw [Finset.sum_map] at h₁
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) h₁
    rw [smul_apply,Measure.dirac_apply' _ hS,smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_left _ _)) _
  have hQ' : ∑ k : Fin (K+1), ENNReal.ofReal (v k) • Measure.dirac (a k) ≤ Q := by
    refine Measure.le_iff.mpr fun S hS => ?_
    rw [hQ.eq,Finset.sum_range,sum_apply,sum_apply]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _
  have h₁ :=
      transport_le (c := edist) measurable_edist (fun k => ENNReal.ofReal_ne_top) hP hQ'
        (hz.series.ae hz.location) (hQ.series.ae fun k => ha k (Nat.lt_succ_iff.mp k.2))
          (C := ENNReal.ofReal C) fun x hx y hy => by
    rw [edist_dist,dist_eq_norm]; exact ENNReal.ofReal_le_ofReal (hC x hx y hy)
  refine h₁.trans ?_
  have h₂ : ∑ k, ENNReal.ofReal (v k)*edist (z (σ k)).2 (a k) ≤ ENNReal.ofReal s := by
    calc _ ≤ ∑ k, ENNReal.ofReal (v k)*ENNReal.ofReal s := Finset.sum_le_sum fun k _ => mul_le_mul_right (by rw [edist_dist,dist_eq_norm]; exact ENNReal.ofReal_le_ofReal (h k).1) _
      _ = ENNReal.ofReal (∑ k, v k)*ENNReal.ofReal s := by rw [← Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg fun k _ => hv₀ k]
      _ ≤ 1*ENNReal.ofReal s := mul_le_mul_left (ENNReal.ofReal_le_one.mpr hsv) _
      _ = _ := one_mul _
  have h₃ : 1-∑ k, ENNReal.ofReal (v k) ≤ ENNReal.ofReal ((K+1)*t) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hv₀ k,← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun k _ => hv₀ k)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (le_of_eq (show 1-∑ k, v k = ∑ k : Fin (K+1), (w k-v k) by rw [Finset.sum_sub_distrib,hsum])).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => t) fun k _ => ?_).trans (le_of_eq ?_)
    · have h₄ := (abs_le.mp (h k).2).1
      have h₅ : w k-t ≤ v k := le_min (by linarith) (by linarith)
      linarith
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      rfl
  refine (add_le_add h₂ (mul_le_mul_left h₃ _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add hs (by positivity)]

variable {ρ : Measure E} [ρ.IsAddHaarMeasure] {f : E → ℝ} {μ : Measure E} [IsProbabilityMeasure μ] {Θ : Set E} {Q : Measure E} [IsProbabilityMeasure Q] {K : ℕ} {w : ℕ → ℝ} {a : ℕ → E} {m : ℝ≥0} {G : Measure E} [IsProbabilityMeasure G] {D : ℕ}

/-- **Corollary 1.** With posterior probability converging to one in mean, a permutation matches the
first `K+1` atoms and weights with the true ones up to `n^(-1/2+γ)`, and the Wasserstein distance
has the same bound. The exceptional events are in the measurable sets of `exists_posterior_shape`.
-/
theorem exists_perm_atoms_close (h : Setting ρ f μ Θ Q K w a m G D)
    {R : ∀ n, Kernel (Fin n → E) (ℕ → ℝ × E)} [∀ n, IsMarkovKernel (R n)]
      (hs : IsProbabilityMeasure (sticks m G))
        (hR : ∀ n, IsPosterior (sticks m G) (model μ n) (R n))
    {γ : ℝ} (hγ : 0 < γ) : Tendsto (fun n => ∫⁻ x, R n x {z | (∃ σ : Equiv.Perm (Fin (K+1)), ∀ k : Fin (K+1), ‖(z (σ k)).2-a k‖ ≤ (n : ℝ)^(-(1/2-γ)) ∧ abs (weight z (σ k)-w k) ≤ (n : ℝ)^(-(1/2-γ))) ∧
      wasserstein 1 (mixing z : Measure E) Q ≤ ENNReal.ofReal ((n : ℝ)^(-(1/2-γ)))}ᶜ ∂data Q μ n) atTop (𝓝 0) := by
  set β := min γ (1/4)/2 with hβ
  have hβ₀ : 0 < β := by positivity
  have hβ₁ : β < γ := by linarith [min_le_left γ (1/4),show 0 < min γ (1/4) by positivity]
  obtain ⟨δ,hδ,hδ₁,hsep,A,hA,V,-,hV,hz⟩ :=
      exists_posterior_shape h hs hR hβ₀ (by linarith [min_le_right γ (1/4)])
  have hd (j k : Fin (K+1)) (hjk : j ≠ k) : Disjoint (Metric.ball (a j) δ) (Metric.ball (a k) δ) := Metric.ball_disjoint_ball (by rw [dist_eq_norm]; linarith [hsep j k hjk])
  obtain ⟨c,hc,hcw⟩ : ∃ c > 0, ∀ k : Fin (K+1), 4*c ≤ w k := by
    refine ⟨Finset.univ.inf' ⟨0,Finset.mem_univ 0⟩ (fun k : Fin (K+1) => w k)/4,div_pos ((Finset.lt_inf'_iff _).mpr fun k _ => h.truth.pos k (Nat.lt_succ_iff.mp k.2)) (by norm_num),fun k => ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num)]
    exact Finset.inf'_le _ (Finset.mem_univ k)
  obtain ⟨r,hr⟩ := h.compact.isBounded.subset_closedBall 0
  set C := 2*max r 0 with hCd
  have hC₀ : 0 ≤ C := by positivity
  have hC : ∀ x ∈ Θ, ∀ y ∈ Θ, ‖x-y‖ ≤ C := fun x hx y hy => by
    have h₁ := mem_closedBall_zero_iff.mp (hr hx)
    have h₂ := mem_closedBall_zero_iff.mp (hr hy)
    linarith [norm_sub_le x y,le_max_left r 0]
  let e : ℕ → ℝ := fun n => scale A n+(n : ℝ)^(-(1/2-β))
  have oe : Order e (1/2-β) := ((scale_order hA.le).mono (by linarith)).add (order_power _)
  set B := 2*(K+1)/c+2+(K+1)*2*C with hB
  have hB₀ : 0 < B := by positivity
  have h₁ := ((order_const hB₀.le).mul oe).bound (γ-β) (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h₁,oe.eventually_le (by linarith [min_le_right γ (1/4)]) hc] with n h₂ h₃
  refine lintegral_mono fun x => measure_mono fun z hzn => ?_
  by_contra h₄
  obtain ⟨hg,hcl,hrem⟩ := hz n z h₄
  have hs₀ : 0 ≤ scale A n := mul_nonneg hA.le (Real.sqrt_nonneg _)
  have hp₀ : 0 ≤ (n : ℝ)^(-(1/2-β)) := by positivity
  have he₀ : 0 ≤ e n := add_nonneg hs₀ hp₀
  have hse : scale A n ≤ e n := le_add_of_nonneg_right hp₀
  have hcl' : Close (mixing z : Measure E) (fun k : Fin (K+1) => a k) (fun k => w k) δ (e n) := ⟨hcl.outside.trans hse,fun k => (hcl.mass k).trans hse,fun k => (hcl.mean k).trans hse,fun k => (hcl.spread k).trans hse⟩
  obtain ⟨σ,hσ⟩ := exists_matching hg hcl' hd hδ hδ₁ (hrem.le.trans (le_add_of_nonneg_left hs₀)) hc hcw h₃
  have h₅ : B*e n ≤ (n : ℝ)^(-(1/2-γ)) := by
    have h₆ : γ-β-(0+(1/2-β)) = -(1/2-γ) := by ring
    rwa [h₆] at h₂
  have h₇ : B*e n = 2*(K+1)/c*e n+2*e n+(K+1)*(2*e n)*C := by rw [hB]; ring
  have h₈ : 0 ≤ 2*(K+1)/c*e n := by positivity
  have h₉ : 0 ≤ (K+1)*(2*e n)*C := by positivity
  refine hzn ⟨⟨σ,fun k => ⟨(hσ k).1.trans (by linarith),(hσ k).2.trans (by linarith)⟩⟩,?_⟩
  exact (wasserstein_le h.truth h.location hC₀ hC hg h₈ (by positivity) hσ).trans
      (ENNReal.ofReal_le_ofReal (by linarith))

end NonparametricBayes.AtomMatching
end
