/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.StickPaths
public import NonparametricBayes.SpeciesSampling.HeadSticks
public import NonparametricBayes.Posterior.AtomicMass

/-! # A stick-breaking measure split after finitely many sticks
GV (2017), the proof of Theorem 14.37, pp. 469–470. The random measure is the sum of the first atoms and a multiple of a random measure of the same kind, which uses the later breaks and locations only.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.SpeciesSampling

variable {S : Type*} [MeasurableSpace S]

/-- A measure with total mass one as a probability measure. Other measures are replaced by a default. -/
def orElse (p : Measure S × ProbabilityMeasure S) : ProbabilityMeasure S := if h : p.1 univ = 1 then ⟨p.1,⟨h⟩⟩ else p.2

theorem orElse_coe {μ : Measure S} (h : μ univ = 1) (Q : ProbabilityMeasure S) : (orElse (μ,Q) : Measure S) = μ := by simp [orElse,h]

theorem measurable_orElse : Measurable (orElse (S := S)) := by
  refine Measurable.subtype_mk (f := fun p : Measure S × ProbabilityMeasure S => (orElse p : Measure S)) (h := fun p => (orElse p).property) ?_
  have hm : MeasurableSet {p : Measure S × ProbabilityMeasure S | p.1 univ = 1} := ((Measure.measurable_coe .univ).comp measurable_fst) (measurableSet_singleton 1)
  have h : (fun p : Measure S × ProbabilityMeasure S => (orElse p : Measure S)) = {p : Measure S × ProbabilityMeasure S | p.1 univ = 1}.piecewise (fun p => p.1) fun p => (p.2 : Measure S) := by
    funext p
    by_cases h : p.1 univ = 1 <;> simp [orElse,h]
  change Measurable fun p : Measure S × ProbabilityMeasure S => (orElse p : Measure S)
  rw [h]
  exact Measurable.piecewise hm measurable_fst (measurable_subtypeVal.comp measurable_snd)

/-- Atoms with given masses and a multiple of a probability measure. -/
def headMeasure {K : ℕ} (y : Fin K → S) (p : ((Fin K → ℝ) × ℝ) × ProbabilityMeasure S) : Measure S :=
  atomicMass y p.1.1+ENNReal.ofReal p.1.2 • (p.2 : Measure S)

theorem measurable_headMeasure {K : ℕ} (y : Fin K → S) : Measurable (headMeasure y) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [headMeasure,add_apply,smul_apply,smul_eq_mul]
  have h₁ : Measurable fun p : ((Fin K → ℝ) × ℝ) × ProbabilityMeasure S => atomicMass y p.1.1 A := (Measure.measurable_coe hA).comp ((measurable_atomicMass y).comp measurable_fst.fst)
  have h₂ : Measurable fun p : ((Fin K → ℝ) × ℝ) × ProbabilityMeasure S => (p.2 : Measure S) A := (Measure.measurable_coe hA).comp (measurable_subtypeVal.comp measurable_snd)
  exact h₁.add (measurable_fst.snd.ennreal_ofReal.mul h₂)

/-- The random probability measure with these atoms and this multiple. If the total mass is not one, the value is the given probability measure. -/
def headDraw {K : ℕ} (y : Fin K → S) (p : ((Fin K → ℝ) × ℝ) × ProbabilityMeasure S) : ProbabilityMeasure S := orElse (headMeasure y p,p.2)

theorem measurable_headDraw {K : ℕ} (y : Fin K → S) : Measurable (headDraw y) :=
  measurable_orElse.comp ((measurable_headMeasure y).prodMk measurable_snd)

theorem stickRemainder_add (v : ℕ → ℝ) (K k : ℕ) : stickRemainder v (K+k) = stickRemainder v K*stickRemainder (fun i => v (K+i)) k := Finset.prod_range_add _ _ _

theorem stickMass_add {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) (K k : ℕ) : stickMass v (K+k) = ENNReal.ofReal (stickRemainder v K)*stickMass (fun i => v (K+i)) k := by
  unfold stickMass stickWeight
  rw [← ENNReal.ofReal_mul (stickRemainder_mem hv K).1,stickRemainder_add,mul_assoc]

theorem headSticks_eq (v : ℕ → ℝ) (K : ℕ) : HeadSticks.headSticks (fun j : Fin K => v j) = (fun j : Fin K => stickWeight v j,stickRemainder v K) := by
  refine Prod.ext (funext fun j => ?_) (Fin.prod_univ_eq_prod_range (fun i => 1-v i) K)
  have h : ∏ i ∈ Finset.Iio j, (1-v i) = ∏ i ∈ Finset.range j, (1-v i) := by
    rw [← Nat.Iio_eq_range,← Fin.map_valEmbedding_Iio,Finset.prod_map]
    rfl
  change (∏ i ∈ Finset.Iio j, (1-v i))*v j = _
  rw [h]
  rfl

/-- The random measure of sticks after a split. -/
theorem draw_eq_headDraw {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) (K : ℕ)
    (h₁ : ∑' i, stickMass (fun i => v (K+i)) i = 1) (θ : ℕ → S) :
    draw (stickMass v,θ) = headDraw (fun j : Fin K => θ j) (HeadSticks.headSticks fun j : Fin K => v j,draw (stickMass fun i => v (K+i),fun i => θ (K+i))) := by
  have hs (f : ℕ → ℝ≥0∞) : ∑' i, stickMass v i*f i = ∑ j : Fin K, stickMass v j*f j+ENNReal.ofReal (stickRemainder v K)*∑' i, stickMass (fun i => v (K+i)) i*f (K+i) := by
    rw [← ENNReal.tsum_mul_left,Fin.sum_univ_eq_sum_range (fun j => stickMass v j*f j) K,← Summable.sum_add_tsum_nat_add' (k := K) CompleteLattice.summable]
    refine congrArg _ (tsum_congr fun i => ?_)
    rw [add_comm i K,stickMass_add hv,mul_assoc]
  let Q : ProbabilityMeasure S := draw (stickMass fun i => v (K+i),fun i => θ (K+i))
  have hQ : (Q : Measure S) = atomicSeries (fun i => θ (K+i)) (stickMass fun i => v (K+i)) := seriesDraw_coe _ 0 h₁
  have hm : headMeasure (fun j : Fin K => θ j) (HeadSticks.headSticks fun j : Fin K => v j,Q) = atomicSeries θ (stickMass v) := by
    refine Measure.ext fun A hA => ?_
    rw [atomicSeries_apply _ _ hA,hs]
    unfold headMeasure
    rw [headSticks_eq,add_apply,smul_apply,hQ,atomicSeries_apply _ _ hA,smul_eq_mul]
    refine congrArg (· + _) ?_
    simp only [atomicMass,sum_apply,smul_apply,smul_eq_mul,Measure.dirac_apply' _ hA]
    rfl
  have ht : ∑' i, stickMass v i = 1 := by
    have h := hs fun _ => 1
    simp only [mul_one] at h
    rw [h,h₁,mul_one,Fin.sum_univ_eq_sum_range (fun j => stickMass v j) K]
    unfold stickMass
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => stickWeight_nonneg hv i,stick_sum,← ENNReal.ofReal_add (sub_nonneg.mpr (stickRemainder_mem hv K).2) (stickRemainder_mem hv K).1,
      sub_add_cancel,ENNReal.ofReal_one]
  refine Subtype.ext ?_
  have hu : headMeasure (fun j : Fin K => θ j) (HeadSticks.headSticks fun j : Fin K => v j,Q) univ = 1 := by rw [hm,atomicSeries_univ,ht]
  exact (seriesDraw_coe θ 0 ht).trans (hm.symm.trans (orElse_coe hu Q).symm)

/-- A sequence of independent variables, split into the first ones and the others. -/
theorem map_infinitePi_eq_prod_pi {E : Type*} [MeasurableSpace E] (μ : ℕ → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (K : ℕ) :
    (Measure.infinitePi μ).map (fun v => ((fun j : Fin K => v j),fun i => v (K+i))) = (Measure.pi fun j : Fin K => μ j).prod (Measure.infinitePi fun i => μ (K+i)) := by
  have hsp : ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).map (splice K) = Measure.infinitePi μ := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have h : splice K ⁻¹' (Set.pi s t) = Set.pi (s.filter (· < K)) t ×ˢ Set.pi (s.filter fun k => ¬k < K) t := by
      ext p
      simp only [mem_preimage,Set.mem_pi,Set.mem_prod,Finset.mem_coe,Finset.mem_filter,splice]
      constructor
      · exact fun h => ⟨fun k hk => by simpa [hk.2] using h k hk.1,fun k hk => by simpa [hk.2] using h k hk.1⟩
      · intro h k hk
        split_ifs with h₁
        · exact h.1 k ⟨hk,h₁⟩
        · exact h.2 k ⟨hk,h₁⟩
    rw [Measure.map_apply (measurable_splice K) (.pi s.countable_toSet fun i hi => ht i (Finset.mem_coe.mp hi)),h,Measure.prod_prod,
      Measure.infinitePi_pi _ fun i hi => ht i (Finset.mem_of_mem_filter i hi),
      Measure.infinitePi_pi _ fun i hi => ht i (Finset.mem_of_mem_filter i hi)]
    exact Finset.prod_filter_mul_prod_filter_not s _ _
  have hf : Measurable fun (v : ℕ → E) (j : Fin K) => v j := Measurable.of_eval fun j => measurable_pi_apply _
  have hg : Measurable fun (v : ℕ → E) i => v (K+i) := Measurable.of_eval fun i => measurable_pi_apply _
  have h₁ : (Measure.infinitePi μ).map (fun v (j : Fin K) => v j) = Measure.pi fun j : Fin K => μ j :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := μ) Fin.val_injective).trans (Measure.infinitePi_eq_pi _)
  have h₂ : (Measure.infinitePi μ).map (fun v i => v (K+i)) = Measure.infinitePi fun i => μ (K+i) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := μ) (add_right_injective K)
  conv_lhs => rw [← hsp]
  rw [Measure.map_map (hf.prodMk hg) (measurable_splice K),← h₁,← h₂,Measure.map_prod_map _ _ hf hg]
  refine congrArg (fun f => Measure.map f _) (funext fun p => Prod.ext (funext fun j => ?_) (funext fun i => ?_))
  · exact ite_eq_left j.isLt
  · exact ite_eq_right (not_lt.mpr (Nat.le_add_right K i))

/-- The process with independent sticks as a function of the breaks and the locations. -/
theorem speciesLaw_eq_map_draw (κ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (κ i)] (G : Measure S)
    [IsProbabilityMeasure G] :
    speciesLaw (stickLaw κ) G = ((Measure.infinitePi κ).prod (locations G)).map fun q => draw (stickMass q.1,q.2) := by
  have h := Measure.map_prod_map (Measure.infinitePi κ) (locations G) measurable_stickMass measurable_id
  rw [Measure.map_id] at h
  unfold speciesLaw stickLaw
  rw [h,Measure.map_map measurable_draw (measurable_stickMass.prodMap measurable_id)]
  rfl

theorem measurable_stickDraw : Measurable fun q : (ℕ → ℝ) × (ℕ → S) => draw (stickMass q.1,q.2) :=
  measurable_draw.comp ((measurable_stickMass.comp measurable_fst).prodMk measurable_snd)

section Product
variable {A B C D E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E]

theorem measurable_joined {a : A → D} (ha : Measurable a) {b : B × C → E} (hb : Measurable b) {h : D × E → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun r : (A × B) × C => h (a r.1.1,b (r.1.2,r.2)) :=
  hh.comp ((ha.comp measurable_fst.fst).prodMk (hb.comp (measurable_fst.snd.prodMk measurable_snd)))

theorem lintegral_joined (μ : Measure A) (ν : Measure B) (ρ : Measure C) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {a : A → D} (ha : Measurable a) {b : B × C → E} (hb : Measurable b) {h : D × E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ q, ∫⁻ r, h (a q.1,b (q.2,r)) ∂ρ ∂μ.prod ν = ∫⁻ p, h p ∂(μ.map a).prod ((ν.prod ρ).map b) := by
  have hm : Measurable fun p : A × B × C => h (Prod.map a b p) := hh.comp (ha.prodMap hb)
  rw [Measure.map_prod_map _ _ ha hb,lintegral_map hh (ha.prodMap hb),← Measure.prodAssoc_prod,lintegral_map hm (MeasurableEquiv.measurable _)]
  exact (lintegral_prod _ (measurable_joined ha hb hh).aemeasurable).symm

theorem measurable_joined_section (x : D) (y : B) {b : B × C → E} (hb : Measurable b) {h : D × E → ℝ≥0∞} (hh : Measurable h) : Measurable fun r : C => h (x,b (y,r)) := by
  have h₁ : Measurable fun r : C => b (y,r) := hb.comp measurable_prodMk_left
  exact hh.comp (measurable_const.prodMk h₁)

end Product

/-- Later locations have the law of all locations. -/
theorem lintegral_later (G : Measure S) [IsProbabilityMeasure G] (K : ℕ) {F : (ℕ → S) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ θ, F (fun i => θ (K+i)) ∂locations G = ∫⁻ θ, F θ ∂locations G := by
  have hθ : (locations G).map (fun θ i => θ (K+i)) = locations G := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => G) (add_right_injective K)
  have hθm : Measurable fun (θ : ℕ → S) i => θ (K+i) := Measurable.of_eval fun i => measurable_pi_apply _
  conv_rhs => rw [← hθ]
  exact (lintegral_map hF hθm).symm

/-- The law of the random measure of independent sticks, when the first locations are fixed. -/
theorem lintegral_split {κ : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (κ i)] (hκ : ∀ i, ∀ᵐ s ∂κ i, s ∈ Icc (0 : ℝ) 1) (K : ℕ)
    (h₁ : ∀ᵐ v ∂Measure.infinitePi fun i => κ (K+i), ∑' i, stickMass v i = 1) (G : Measure S) [IsProbabilityMeasure G] (y : Fin K → S) {g : (ℕ → S) → ℕ → S} (hgm : Measurable g)
    (hg : ∀ θ, ∀ j : Fin K, g θ j = y j) (hg' : ∀ θ i, g θ (K+i) = θ (K+i)) {f : ProbabilityMeasure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, ∫⁻ θ, f (draw (w,g θ)) ∂locations G ∂stickLaw κ =
      ∫⁻ p, f (headDraw y p) ∂((Measure.pi fun j : Fin K => κ j).map HeadSticks.headSticks).prod (speciesLaw (stickLaw fun i => κ (K+i)) G) := by
  have hd : Measurable fun q : (ℕ → ℝ≥0∞) × (ℕ → S) => f (draw (q.1,g q.2)) := hf.comp (measurable_draw.comp (measurable_fst.prodMk (hgm.comp measurable_snd)))
  let h (p : ((Fin K → ℝ) × ℝ) × ProbabilityMeasure S) : ℝ≥0∞ := f (headDraw y p)
  let b (q : (ℕ → ℝ) × (ℕ → S)) : ProbabilityMeasure S := draw (stickMass q.1,q.2)
  have hh : Measurable h := hf.comp (measurable_headDraw y)
  have hb : Measurable b := measurable_stickDraw
  have hΦ₀ := measurable_joined HeadSticks.measurable_headSticks hb hh
  have hΦ := hΦ₀.lintegral_prod_right' (ν := locations G)
  have hsp : Measurable fun v : ℕ → ℝ => ((fun j : Fin K => v j),fun i => v (K+i)) :=
    (Measurable.of_eval fun j => measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply _)
  have h₁' : ∀ᵐ v ∂Measure.infinitePi κ, ∑' i, stickMass (fun i => v (K+i)) i = 1 := by
    have h : (Measure.infinitePi κ).map (fun v i => v (K+i)) = Measure.infinitePi fun i => κ (K+i) := Measure.map_infinitePi_infinitePi_of_inj (P := κ) (add_right_injective K)
    rw [← h] at h₁
    exact ae_of_ae_map (Measurable.of_eval fun i => measurable_pi_apply _).aemeasurable h₁
  change _ = ∫⁻ p, h p ∂_
  rw [speciesLaw_eq_map_draw,← lintegral_joined _ _ _ HeadSticks.measurable_headSticks hb hh]
  unfold stickLaw
  rw [lintegral_map hd.lintegral_prod_right' measurable_stickMass,← map_infinitePi_eq_prod_pi κ K,
      lintegral_map hΦ hsp]
  refine lintegral_congr_ae ?_
  filter_upwards [breaks_mem hκ,h₁'] with v hv hv'
  have h₂ := measurable_joined_section (HeadSticks.headSticks fun j : Fin K => v j) (fun i => v (K+i)) hb hh
  refine Eq.trans (lintegral_congr fun θ => ?_) (lintegral_later G K h₂)
  change f (draw (stickMass v,g θ)) = f _
  rw [draw_eq_headDraw hv K hv']
  simp only [hg,hg']
  rfl

end NonparametricBayes.SpeciesSampling
