/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.SequentialPicks
public import NonparametricBayes.Dirichlet.AtomicSeries
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Species sampling models
GV (2017), Definition 14.10 and Section 14.2, pp. 446–451. A proper species sampling process is a discrete random probability measure with random weights and independent locations from a common law. If the weights are in size-biased order, the process and a sample from it have the joint law of the sequential scheme on p. 450. Observations join the species in order of appearance, and each new species takes the next weight and the next location. The law of the locations is arbitrary here and can have atoms.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.SpeciesSampling

variable {S : Type*} [MeasurableSpace S]

/-- The sequence of pairs of a weight and a location. -/
def attach (z : (ℕ → ℝ≥0∞) × (ℕ → S)) (i : ℕ) : ℝ≥0∞ × S := (z.1 i,z.2 i)

theorem measurable_attach : Measurable (attach (S := S)) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

/-- The law of independent locations with the common law `G`. -/
abbrev locations (G : Measure S) : Measure (ℕ → S) := Measure.infinitePi fun _ : ℕ => G

theorem map_exchange_eq_locations (G : Measure S) [IsProbabilityMeasure G] (m : ℕ) :
    (locations G).map (exchange m) = locations G := by
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ => S) (fun _ : ℕ => G) (Equiv.swap m (m+1))
  have e : (⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => S) (Equiv.swap m (m+1))) : (ℕ → S) → ℕ → S) = exchange m := by
    funext y i
    have h₁ := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => S) (Equiv.swap m (m+1)) y (Equiv.swap m (m+1) i)
    rwa [Equiv.swap_apply_self] at h₁
  rwa [e] at h

/-- Independent locations keep the symmetry of the weights. -/
theorem swapInvariant_map_attach {ρ : Measure (ℕ → ℝ≥0∞)} [IsProbabilityMeasure ρ]
    (h : SwapInvariant ρ id) (G : Measure S) [IsProbabilityMeasure G] :
    SwapInvariant ((ρ.prod (locations G)).map attach) Prod.fst := by
  intro m F hF
  have hT : Measurable fun w : ℕ → ℝ≥0∞ => tailMass id w (m+1) := measurable_tailMass measurable_id _
  have hT' : Measurable fun y : ℕ → ℝ≥0∞ × S => tailMass Prod.fst y (m+1) := measurable_tailMass measurable_fst _
  have hFa : Measurable fun z : (ℕ → ℝ≥0∞) × (ℕ → S) => F (attach z) := hF.comp measurable_attach
  let H (w : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ θ, F (attach (w,θ)) ∂locations G
  have hH : Measurable H := hFa.lintegral_prod_right'
  have h₁ : ∫⁻ y, tailMass Prod.fst y (m+1)*F y ∂(ρ.prod (locations G)).map attach = ∫⁻ w, tailMass id w (m+1)*H w ∂ρ := by
    have hm : Measurable fun y : ℕ → ℝ≥0∞ × S => tailMass Prod.fst y (m+1)*F y := hT'.mul hF
    have hm' : Measurable fun z : (ℕ → ℝ≥0∞) × (ℕ → S) => tailMass Prod.fst (attach z) (m+1)*F (attach z) := hm.comp measurable_attach
    rw [lintegral_map hm measurable_attach,lintegral_prod _ hm'.aemeasurable]
    refine lintegral_congr fun w => ?_
    have hw : Measurable fun θ : ℕ → S => F (attach (w,θ)) := hFa.comp measurable_prodMk_left
    exact lintegral_const_mul (tailMass id w (m+1)) hw
  have h₂ : ∫⁻ y, tailMass Prod.fst y (m+1)*F (exchange m y) ∂(ρ.prod (locations G)).map attach = ∫⁻ w, tailMass id w (m+1)*H (exchange m w) ∂ρ := by
    have hm : Measurable fun y : ℕ → ℝ≥0∞ × S => tailMass Prod.fst y (m+1)*F (exchange m y) := hT'.mul (hF.comp (measurable_exchange m))
    have hm' : Measurable fun z : (ℕ → ℝ≥0∞) × (ℕ → S) => tailMass Prod.fst (attach z) (m+1)*F (exchange m (attach z)) := hm.comp measurable_attach
    rw [lintegral_map hm measurable_attach,lintegral_prod _ hm'.aemeasurable]
    refine lintegral_congr fun w => ?_
    have hw : Measurable fun θ : ℕ → S => F (attach (exchange m w,θ)) := hFa.comp measurable_prodMk_left
    have hw' : Measurable fun θ : ℕ → S => F (attach (exchange m w,exchange m θ)) := hw.comp (measurable_exchange m)
    refine (lintegral_const_mul (tailMass id w (m+1)) hw').trans (congrArg _ ?_)
    exact (lintegral_map hw (measurable_exchange m)).symm.trans (by rw [map_exchange_eq_locations])
  rw [h₁,h₂]
  exact h m H hH

/-- The random probability measure with given weights and locations. -/
def draw (z : (ℕ → ℝ≥0∞) × (ℕ → S)) : ProbabilityMeasure S := seriesDraw z.2 z.1 0

theorem measurable_draw : Measurable (draw (S := S)) := measurable_seriesDraw measurable_snd measurable_fst 0

theorem draw_permute_eq (e : Equiv.Perm ℕ) {w : ℕ → ℝ≥0∞} (hw : ∑' i, w i = 1) (θ : ℕ → S) :
    draw (w ∘ e,θ ∘ e) = draw (w,θ) := by
  refine Subtype.ext ?_
  have h : ∑' i, (w ∘ e) i = 1 := (e.tsum_eq w).trans hw
  refine (seriesDraw_coe (θ ∘ e) 0 h).trans (Eq.trans ?_ (seriesDraw_coe θ 0 hw).symm)
  refine Measure.ext fun A hA => ?_
  rw [atomicSeries_apply _ _ hA,atomicSeries_apply _ _ hA]
  exact e.tsum_eq fun i => w i*A.indicator 1 (θ i)

theorem lintegral_draw {w : ℕ → ℝ≥0∞} (hw : ∑' i, w i = 1) (θ : ℕ → S) {n : ℕ} {f : (Fin n → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : Fin n => (draw (w,θ) : Measure S)) = ∑' J : Fin n → ℕ, (∏ i, w (J i))*f (fun i => θ (J i)) := by
  let ν : Measure ℕ := atomicSeries id w
  have hν : IsProbabilityMeasure ν := ⟨(atomicSeries_univ id w).trans hw⟩
  have hθ : Measurable θ := .of_discrete
  have h₁ : (draw (w,θ) : Measure S) = ν.map θ := by
    refine (seriesDraw_coe θ 0 hw).trans (Measure.ext fun A hA => ?_)
    rw [Measure.map_apply hθ hA,atomicSeries_apply _ _ hA,atomicSeries_apply _ _ (hθ hA)]
    rfl
  have h₂ (j : ℕ) : ν {j} = w j := by
    rw [atomicSeries_apply _ _ (measurableSet_singleton j),tsum_eq_single j fun i hi => by simp [hi]]
    simp
  have hm : Measurable fun (J : Fin n → ℕ) i => θ (J i) := .of_discrete
  have : IsProbabilityMeasure (ν.map θ) := (Measure.isProbabilityMeasure_map_iff hθ.aemeasurable).mpr inferInstance
  rw [h₁,← Measure.pi_map_pi fun _ => hθ.aemeasurable,lintegral_map hf hm,lintegral_countable']
  refine tsum_congr fun J => ?_
  rw [Measure.pi_singleton,mul_comm]
  simp_rw [h₂]

theorem measurable_drawn {n : ℕ} {F : ProbabilityMeasure S × (Fin n → S) → ℝ≥0∞} (hF : Measurable F) (c : Fin n → ℕ) :
    Measurable fun z : (ℕ → ℝ≥0∞) × (ℕ → S) => F (draw z,fun i => z.2 (c i)) :=
  hF.comp (measurable_draw.prodMk (Measurable.of_eval fun i => (measurable_pi_apply (c i)).comp measurable_snd))

/-- The weights and the locations of a sequence of pairs. -/
def detach (y : ℕ → ℝ≥0∞ × S) : (ℕ → ℝ≥0∞) × (ℕ → S) := (fun i => (y i).1,fun i => (y i).2)

theorem measurable_detach : Measurable (detach (S := S)) :=
  (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk (Measurable.of_eval fun i => (measurable_pi_apply i).snd)

/-- A function of the drawn measure and a sample, set to zero if the total weight is not one. -/
def drawn {n : ℕ} (F : ProbabilityMeasure S × (Fin n → S) → ℝ≥0∞) (y : ℕ → ℝ≥0∞ × S) (x : Fin n → ℝ≥0∞ × S) : ℝ≥0∞ :=
  {y : ℕ → ℝ≥0∞ × S | tailMass Prod.fst y 0 = 1}.indicator 1 y*F (draw (detach y),fun i => (x i).2)

theorem measurable_drawnValue {n : ℕ} {F : ProbabilityMeasure S × (Fin n → S) → ℝ≥0∞} (hF : Measurable F) : Measurable (Function.uncurry (drawn F)) := by
  have hA : MeasurableSet {y : ℕ → ℝ≥0∞ × S | tailMass Prod.fst y 0 = 1} := measurable_tailMass measurable_fst 0 (measurableSet_singleton 1)
  have h₀ : Measurable fun p : (ℕ → ℝ≥0∞ × S) × (Fin n → ℝ≥0∞ × S) => draw (detach p.1) := (measurable_draw.comp measurable_detach).comp measurable_fst
  have h₁ : Measurable fun p : (ℕ → ℝ≥0∞ × S) × (Fin n → ℝ≥0∞ × S) => fun i => (p.2 i).2 :=
    Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).snd
  have h₂ : Measurable fun p : (ℕ → ℝ≥0∞ × S) × (Fin n → ℝ≥0∞ × S) => F (draw (detach p.1),fun i => (p.2 i).2) := hF.comp (h₀.prodMk h₁)
  exact ((measurable_one.indicator hA).comp measurable_fst).mul h₂

theorem drawn_exchange_eq {n : ℕ} (F : ProbabilityMeasure S × (Fin n → S) → ℝ≥0∞) (m : ℕ)
    (y : ℕ → ℝ≥0∞ × S) (x : Fin n → ℝ≥0∞ × S) :
    drawn F (exchange m y) x = drawn F y x := by
  have h₂ : exchange m y ∈ {y : ℕ → ℝ≥0∞ × S | tailMass Prod.fst y 0 = 1} ↔ y ∈ {y : ℕ → ℝ≥0∞ × S | tailMass Prod.fst y 0 = 1} := by
    change tailMass Prod.fst (exchange m y) 0 = 1 ↔ tailMass Prod.fst y 0 = 1
    rw [tailMass_exchange_eq _ _ (Nat.zero_le m)]
  unfold drawn
  by_cases hy : y ∈ {y : ℕ → ℝ≥0∞ × S | tailMass Prod.fst y 0 = 1}
  · rw [indicator_of_mem (h₂.mpr hy),indicator_of_mem hy]
    have h : draw (detach (exchange m y)) = draw (detach y) :=
        draw_permute_eq (w := (detach y).1) (Equiv.swap m (m+1)) hy (detach y).2
    rw [h]
    rfl
  · rw [indicator_of_notMem (fun h => hy (h₂.mp h)),indicator_of_notMem hy,zero_mul,zero_mul]

theorem drawn_eq {n : ℕ} (F : ProbabilityMeasure S × (Fin n → S) → ℝ≥0∞) (c : Fin n → ℕ)
    {z : (ℕ → ℝ≥0∞) × (ℕ → S)} (hz : ∑' i, z.1 i = 1) :
    drawn F (attach z) (fun i => attach z (c i)) = F (draw z,fun i => z.2 (c i)) := by
  have h : attach z ∈ {y : ℕ → ℝ≥0∞ × S | tailMass Prod.fst y 0 = 1} := hz
  unfold drawn
  rw [indicator_of_mem h]
  exact one_mul _

omit [MeasurableSpace S] in
theorem pathWeight_attach_eq (z : (ℕ → ℝ≥0∞) × (ℕ → S)) {k : ℕ} (c : Fin k → ℕ) :
    pathWeight Prod.fst (attach z) c = pathWeight id z.1 c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold pathWeight
    rw [ih]
    rfl

/-- Sums over drawn samples are sums over marked sequences. -/
theorem lintegral_marked {ρ : Measure (ℕ → ℝ≥0∞)} (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) (G : Measure S) [IsProbabilityMeasure G] {n : ℕ}
    {F : ProbabilityMeasure S × (Fin n → S) → ℝ≥0∞} (hF : Measurable F) {W : (ℕ → ℝ≥0∞ × S) → ℝ≥0∞} (hW : Measurable W) (c : Fin n → ℕ) :
    ∫⁻ y, W y*drawn F y (fun i => y (c i)) ∂(ρ.prod (locations G)).map attach = ∫⁻ z, W (attach z)*F (draw z,fun i => z.2 (c i)) ∂ρ.prod (locations G) := by
  have h₂ : Measurable fun y : ℕ → ℝ≥0∞ × S => drawn F y fun i => y (c i) :=
    (measurable_drawnValue hF).comp (measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (c i)))
  have hm : Measurable fun y : ℕ → ℝ≥0∞ × S => W y*drawn F y fun i => y (c i) := hW.mul h₂
  rw [lintegral_map hm measurable_attach]
  have h₁' : ∀ᵐ z ∂ρ.prod (locations G), ∑' i, z.1 i = 1 := Measure.quasiMeasurePreserving_fst.ae h₁
  exact lintegral_congr_ae (h₁'.mono fun z hz => congrArg _ (drawn_eq F c hz))

theorem lintegral_map_attach_ne_top {ρ : Measure (ℕ → ℝ≥0∞)} [IsProbabilityMeasure ρ]
    (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) (G : Measure S) [IsProbabilityMeasure G] :
    ∫⁻ y, tailMass Prod.fst y 0 ∂(ρ.prod (locations G)).map attach ≠ ∞ := by
  have h₁' : ∀ᵐ z ∂ρ.prod (locations G), ∑' i, z.1 i = 1 := Measure.quasiMeasurePreserving_fst.ae h₁
  rw [lintegral_map (measurable_tailMass measurable_fst 0) measurable_attach]
  have h : ∫⁻ z, tailMass Prod.fst (attach z) 0 ∂ρ.prod (locations G) = ∫⁻ _, 1 ∂ρ.prod (locations G) := lintegral_congr_ae (h₁'.mono fun z hz => hz)
  rw [h]
  simp

/-- The joint law of a species sampling process and a sample, for weights in size-biased order. The sample is generated by the sequential scheme on p. 450. The right side is the scheme behind (14.10). The conditional law in (14.10) itself is not stated here. The partition probabilities in Corollary 14.14 follow in `PathWeights`. -/
theorem species_joint_eq {ρ : Measure (ℕ → ℝ≥0∞)} [IsProbabilityMeasure ρ] (hs : SwapInvariant ρ id)
    (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1)
    (G : Measure S) [IsProbabilityMeasure G] {n : ℕ} {F : ProbabilityMeasure S × (Fin n → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, ∫⁻ x, F (draw z,x) ∂(Measure.pi fun _ : Fin n => (draw z : Measure S)) ∂ρ.prod (locations G) =
      ∑' c : Fin n → ℕ, ∫⁻ z, pathWeight id z.1 c*F (draw z,fun i => z.2 (c i)) ∂ρ.prod (locations G) := by
  have h :=
      sequential_picks_eq (swapInvariant_map_attach hs G) measurable_fst
        (lintegral_map_attach_ne_top h₁ G) (measurable_drawnValue hF) (drawn_exchange_eq F)
  have hp (J : Fin n → ℕ) : Measurable fun y : ℕ → ℝ≥0∞ × S => ∏ i, (y (J i)).1 := Finset.measurable_fun_prod _ fun i _ => (measurable_pi_apply (J i)).fst
  have h₂ (J : Fin n → ℕ) := lintegral_marked h₁ G hF (hp J) J
  have h₃ (c : Fin n → ℕ) := lintegral_marked h₁ G hF (measurable_pathWeight measurable_fst c) c
  simp only [h₂,h₃,pathWeight_attach_eq] at h
  rw [← h]
  have hm (J : Fin n → ℕ) : Measurable fun z : (ℕ → ℝ≥0∞) × (ℕ → S) => (∏ i, (attach z (J i)).1)*F (draw z,fun i => z.2 (J i)) :=
    ((hp J).comp measurable_attach).mul (measurable_drawn hF J)
  rw [← lintegral_tsum fun J => (hm J).aemeasurable]
  have h₁' : ∀ᵐ z ∂ρ.prod (locations G), ∑' i, z.1 i = 1 := Measure.quasiMeasurePreserving_fst.ae h₁
  exact lintegral_congr_ae (h₁'.mono fun z hz => lintegral_draw hz z.2 (hF.comp measurable_prodMk_left))

end NonparametricBayes.SpeciesSampling
