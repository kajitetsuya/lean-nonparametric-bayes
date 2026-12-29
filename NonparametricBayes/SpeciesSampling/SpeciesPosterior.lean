/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.SpeciesSampling.SpeciesModel
public import NonparametricBayes.SpeciesSampling.PointFrequencies
public import NonparametricBayes.SpeciesSampling.SamplingFormula
public import NonparametricBayes.Posterior.FiniteExperiment
public import NonparametricBayes.Posterior.Posterior
public import NonparametricBayes.Dirichlet.ProcessUpdate

/-! # The posterior distribution of a species sampling process
GV (2017), Theorem 14.18, p. 453. The weights of the prior are in size-biased order, and the locations are independent with a law without atoms. The posterior is again the law of a discrete random measure. Its first locations are the distinct observations in order of appearance, and the other locations are independent with the law `G`. The law of the weights has a density with respect to the prior law of the weights, which is proportional to the probability of the partition of the observations given the weights.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace NonparametricBayes.SpeciesSampling
open scoped RandomPartition

/-- The labels of the blocks of a partition in order of appearance. -/
def blockLabels : ∀ {n : ℕ}, Setoid (Fin n) → Fin n → ℕ
  | 0, _ => Fin.elim0
  | n+1, r => Fin.snoc (α := fun _ => ℕ) (blockLabels (Setoid.comap Fin.castSucc r))
      (if h : ∃ i : Fin n, r i.castSucc (Fin.last n) then blockLabels (Setoid.comap Fin.castSucc r) h.choose else height (blockLabels (Setoid.comap Fin.castSucc r)))

/-- Labels in order of appearance. Each label is an earlier label or the next number. -/
def IsPath : ∀ {n : ℕ}, (Fin n → ℕ) → Prop
  | 0, _ => True
  | n+1, c => IsPath (fun i : Fin n => c i.castSucc) ∧ c (Fin.last n) ≤ height fun i : Fin n => c i.castSucc

theorem pathWeight_eq_zero {E : Type*} (u : E → ℝ≥0∞) (y : ℕ → E) {n : ℕ} {c : Fin n → ℕ} (h : ¬IsPath c) : pathWeight u y c = 0 := by
  induction n with
  | zero => exact absurd trivial h
  | succ n ih =>
    unfold pathWeight
    by_cases h₁ : IsPath fun i : Fin n => c i.castSucc
    · have h₂ : ¬c (Fin.last n) ≤ height fun i : Fin n => c i.castSucc := fun h₂ => h ⟨h₁,h₂⟩
      rw [ite_eq_right fun h₃ => h₂ h₃.le,ite_eq_right fun h₃ => h₂ h₃.le,mul_zero]
    · rw [ih h₁,zero_mul]

theorem IsPath.exists_label_eq {n : ℕ} {c : Fin n → ℕ} (h : IsPath c) {k : ℕ} (hk : k < height c) :
    ∃ i, c i = k := by
  induction n with
  | zero => exact absurd hk (by simp [height])
  | succ n ih =>
    by_cases h₁ : k < height fun i : Fin n => c i.castSucc
    · obtain ⟨i,hi⟩ := ih h.1 h₁
      exact ⟨i.castSucc,hi⟩
    · obtain ⟨i,-,hi⟩ := (Finset.lt_sup_iff).mp hk
      refine Fin.lastCases (fun hi => ⟨Fin.last n,?_⟩) (fun i hi => ?_) i hi
      · have h₂ := h.2
        omega
      · have h₂ := lt_height (fun i : Fin n => c i.castSucc) i
        exact absurd (lt_of_lt_of_le hi h₂) h₁

/-- Labels in order of appearance are determined by their ties. -/
theorem blockLabels_eq {n : ℕ} {c : Fin n → ℕ} (h : IsPath c) : blockLabels (Setoid.ker c) = c := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    have h₀ : Setoid.comap Fin.castSucc (Setoid.ker c) = Setoid.ker fun i : Fin n => c i.castSucc := rfl
    unfold blockLabels
    rw [h₀,ih h.1]
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      split_ifs with h₁
      · exact h₁.choose_spec
      · by_contra h₂
        obtain ⟨i,hi⟩ := h.1.exists_label_eq (lt_of_le_of_ne h.2 (Ne.symm h₂))
        exact h₁ ⟨i,hi⟩
    · rw [Fin.snoc_castSucc]

variable {S : Type*} [MeasurableSpace S]

/-- The locations with the observations in the first places, in order of appearance. -/
def fillIn {n : ℕ} (r : Setoid (Fin n)) (x : Fin n → S) (θ : ℕ → S) (k : ℕ) : S := if h : ∃ i, blockLabels r i = k then x h.choose else θ k

theorem measurable_fillIn {n : ℕ} (r : Setoid (Fin n)) : Measurable fun p : (Fin n → S) × (ℕ → S) => fillIn r p.1 p.2 := by
  refine Measurable.of_eval fun k => ?_
  unfold fillIn
  split_ifs with h
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply k).comp measurable_snd

/-- The first `K` locations from one sequence, and the others from a second one. -/
def splice (K : ℕ) (p : (ℕ → S) × (ℕ → S)) (k : ℕ) : S := if k < K then p.1 k else p.2 k

theorem measurable_splice (K : ℕ) : Measurable (splice (S := S) K) := by
  refine Measurable.of_eval fun k => ?_
  unfold splice
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

theorem map_splice_eq_locations (G : Measure S) [IsProbabilityMeasure G] (K : ℕ) :
    ((locations G).prod (locations G)).map (splice K) = locations G := by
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

omit [MeasurableSpace S] in
/-- With different locations, observing the locations at labels in order of appearance shows the labels and the first locations. -/
theorem fillIn_eq_splice {n : ℕ} {c : Fin n → ℕ} (h : IsPath c) {θ : ℕ → S}
    (hθ : Function.Injective θ) (θ' : ℕ → S) :
    fillIn (Setoid.ker fun i => θ (c i)) (fun i => θ (c i)) θ' = splice (height c) (θ,θ') := by
  have h₀ : (Setoid.ker fun i => θ (c i)) = Setoid.ker c := Setoid.ext fun i j => hθ.eq_iff
  funext k
  unfold fillIn splice
  rw [h₀,blockLabels_eq h]
  split_ifs with h₁ h₂ h₂
  · exact congrArg θ h₁.choose_spec
  · exact absurd (h₁.choose_spec ▸ lt_height c h₁.choose) h₂
  · exact absurd (h.exists_label_eq h₂) h₁
  · rfl

variable (ρ : Measure (ℕ → ℝ≥0∞)) [IsProbabilityMeasure ρ]

/-- The probability of a partition with labels `c`. For labels in order of appearance and weights with sum one, this is the right side of (14.11). -/
def pathProbability {n : ℕ} (c : Fin n → ℕ) : ℝ≥0∞ := ∫⁻ w, pathWeight id w c ∂ρ

/-- The posterior law of the weights, given the labels of the observations. If the labels have probability zero or infinite mass, it is the prior. The second case does not occur for weights with sum one. -/
def weightPosterior {n : ℕ} (c : Fin n → ℕ) : Measure (ℕ → ℝ≥0∞) :=
  if pathProbability ρ c = 0 ∨ pathProbability ρ c = ∞ then ρ else (pathProbability ρ c)⁻¹ • ρ.withDensity fun w => pathWeight id w c

instance isProbabilityMeasure_weightPosterior {n : ℕ} (c : Fin n → ℕ) :
    IsProbabilityMeasure (weightPosterior ρ c) := by
  unfold weightPosterior
  split_ifs with h
  · infer_instance
  · refine ⟨?_⟩
    rw [smul_apply,withDensity_apply _ .univ,setLIntegral_univ]
    exact ENNReal.inv_mul_cancel (fun h₁ => h (.inl h₁)) fun h₁ => h (.inr h₁)

omit [IsProbabilityMeasure ρ] in
theorem lintegral_weightPosterior {n : ℕ} {c : Fin n → ℕ} (hc : pathProbability ρ c ≠ ∞) {f : (ℕ → ℝ≥0∞) → ℝ≥0∞} (hf : Measurable f) :
    pathProbability ρ c*∫⁻ w, f w ∂weightPosterior ρ c = ∫⁻ w, pathWeight id w c*f w ∂ρ := by
  have hp := measurable_pathWeight measurable_id c
  by_cases h : pathProbability ρ c = 0
  · rw [h,zero_mul]
    have h₁ : (fun w => pathWeight id w c) =ᵐ[ρ] 0 := (lintegral_eq_zero_iff hp).mp h
    refine ((lintegral_congr_ae ?_).trans lintegral_zero).symm
    filter_upwards [h₁] with w hw
    rw [hw,Pi.zero_apply,zero_mul]
  · unfold weightPosterior
    rw [ite_eq_right (not_or.mpr ⟨h,hc⟩),lintegral_smul_measure,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel h hc,one_mul]
    exact lintegral_withDensity_eq_lintegral_mul _ hp hf

instance isMarkovKernel_ofFunOfCountable_weightPosterior (n : ℕ) :
    IsMarkovKernel (Kernel.ofFunOfCountable (weightPosterior ρ (n := n))) :=
      ⟨fun c => isProbabilityMeasure_weightPosterior ρ c⟩

/-- The posterior laws of the weights as a kernel. -/
abbrev weightKernel (n : ℕ) : Kernel (Fin n → ℕ) (ℕ → ℝ≥0∞) := Kernel.ofFunOfCountable (weightPosterior ρ (n := n))

omit [MeasurableSpace S] in
theorem measurable_ties [MeasurableSpace S] [MeasurableEq S] {n : ℕ} : Measurable fun x : Fin n → S => Setoid.ker x :=
  RandomPartition.measurable_partition fun i j => measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)

theorem measurable_labels [MeasurableEq S] {n : ℕ} : Measurable fun x : Fin n → S => blockLabels (Setoid.ker x) :=
  (Measurable.of_discrete (f := blockLabels (n := n))).comp measurable_ties

/-- The random measure with the observations in the first places. -/
def fillDraw {n : ℕ} (p : (Fin n → S) × (ℕ → ℝ≥0∞) × (ℕ → S)) : ProbabilityMeasure S := draw (p.2.1,fillIn (Setoid.ker p.1) p.1 p.2.2)

theorem measurable_fillDraw [MeasurableEq S] {n : ℕ} : Measurable (fillDraw (S := S) (n := n)) := by
  have h : Measurable fun q : Setoid (Fin n) × ((Fin n → S) × (ℕ → S)) => fillIn q.1 q.2.1 q.2.2 := measurable_from_prod_countable_right fun r => measurable_fillIn r
  have h₁ : Measurable fun p : (Fin n → S) × (ℕ → ℝ≥0∞) × (ℕ → S) => (Setoid.ker p.1,(p.1,p.2.2)) :=
    (measurable_ties.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd.snd)
  have h₂ : Measurable fun p : (Fin n → S) × (ℕ → ℝ≥0∞) × (ℕ → S) => (p.2.1,fillIn (Setoid.ker p.1) p.1 p.2.2) := measurable_snd.fst.prodMk (h.comp h₁)
  exact measurable_draw.comp h₂

/-- The posterior of a species sampling process, from Theorem 14.18. The weights have their posterior law. The first locations are the distinct observations in order of appearance, and the other locations are independent with the law `G`. -/
def speciesPosterior [MeasurableEq S] (G : Measure S) [IsProbabilityMeasure G] (n : ℕ) : Kernel (Fin n → S) (ProbabilityMeasure S) :=
  (Kernel.id ×ₖ (((weightKernel ρ n).comap _ measurable_labels) ×ₖ Kernel.const _ (locations G))).map fillDraw

instance isMarkovKernel_speciesPosterior [MeasurableEq S] (G : Measure S) [IsProbabilityMeasure G]
    (n : ℕ) : IsMarkovKernel (speciesPosterior ρ G n) := by
  unfold speciesPosterior
  exact Kernel.IsMarkovKernel.map _ measurable_fillDraw

theorem lintegral_speciesPosterior [MeasurableEq S] (G : Measure S) [IsProbabilityMeasure G] {n : ℕ} (x : Fin n → S) {f : ProbabilityMeasure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f P ∂speciesPosterior ρ G n x = ∫⁻ w, ∫⁻ θ, f (draw (w,fillIn (Setoid.ker x) x θ)) ∂locations G ∂weightPosterior ρ (blockLabels (Setoid.ker x)) := by
  have hfd : Measurable fun p : (Fin n → S) × (ℕ → ℝ≥0∞) × (ℕ → S) => f (fillDraw p) := hf.comp measurable_fillDraw
  unfold speciesPosterior
  rw [Kernel.lintegral_map _ measurable_fillDraw _ hf,Kernel.lintegral_prod _ _ _ hfd,Kernel.lintegral_id' hfd.lintegral_prod_right']
  have h : Measurable fun q : (ℕ → ℝ≥0∞) × (ℕ → S) => f (fillDraw (x,q)) := hfd.comp measurable_prodMk_left
  rw [Kernel.lintegral_prod _ _ _ h]
  rfl

theorem pathWeight_le {E : Type*} {u : E → ℝ≥0∞} {y : ℕ → E} (h : tailMass u y 0 ≤ 1) {n : ℕ} (c : Fin n → ℕ) : pathWeight u y c ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    unfold pathWeight
    refine mul_le_one (ih _) ?_
    split_ifs
    · exact ((le_add_right le_rfl).trans_eq (tailMass_eq_add_tailMass u y _).symm).trans
        ((tailMass_le u y _).trans h)
    · exact (tailMass_le u y _).trans h
    · exact zero_le

theorem pathProbability_le {ρ : Measure (ℕ → ℝ≥0∞)} [IsProbabilityMeasure ρ] (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1) {n : ℕ} (c : Fin n → ℕ) : pathProbability ρ c ≤ 1 :=
  (lintegral_mono_ae (h₁.mono fun w hw => pathWeight_le (u := id) (y := w) hw.le c)).trans_eq (by simp)

/-- The law of the species sampling process with the weight law `ρ` and the center measure `G`. It is proper if the weights have sum one almost surely. Otherwise, `draw` uses a point mass as a default. -/
def speciesLaw (G : Measure S) : Measure (ProbabilityMeasure S) := (ρ.prod (locations G)).map draw

instance isProbabilityMeasure_speciesLaw (G : Measure S) [IsProbabilityMeasure G] :
    IsProbabilityMeasure (speciesLaw ρ G) :=
  (Measure.isProbabilityMeasure_map_iff measurable_draw.aemeasurable).mpr inferInstance

/-- The posterior integral for one sequence of labels. -/
theorem path_posterior_eq [StandardBorelSpace S] {ρ : Measure (ℕ → ℝ≥0∞)} [IsProbabilityMeasure ρ]
    (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1)
    (G : Measure S) [IsProbabilityMeasure G] [NullSingletonClass G] {n : ℕ} {F : (Fin n → S) × ProbabilityMeasure S → ℝ≥0∞} (hF : Measurable F) (c : Fin n → ℕ) :
    ∫⁻ z, pathWeight id z.1 c*∫⁻ P, F (fun i => z.2 (c i),P) ∂speciesPosterior ρ G n (fun i => z.2 (c i)) ∂ρ.prod (locations G) =
      ∫⁻ z, pathWeight id z.1 c*F (fun i => z.2 (c i),draw z) ∂ρ.prod (locations G) := by
  by_cases hc : IsPath c
  swap
  · refine lintegral_congr fun z => ?_
    rw [pathWeight_eq_zero id z.1 hc,zero_mul,zero_mul]
  have hw : Measurable fun w : ℕ → ℝ≥0∞ => pathWeight id w c := measurable_pathWeight measurable_id c
  have hθ : Measurable fun (θ : ℕ → S) i => θ (c i) := Measurable.of_eval fun i => measurable_pi_apply (c i)
  let Ψ (z : (ℕ → ℝ≥0∞) × (ℕ → S)) : ℝ≥0∞ := F (fun i => z.2 (c i),draw z)
  have hΨ : Measurable Ψ := hF.comp ((hθ.comp measurable_snd).prodMk measurable_draw)
  let H (x : Fin n → S) : ℝ≥0∞ := ∫⁻ P, F (x,P) ∂speciesPosterior ρ G n x
  have hH : Measurable H := hF.lintegral_kernel_prod_right'
  have hinj : ∀ᵐ θ ∂locations G, Function.Injective θ := by
    filter_upwards [Exchangeable.ae_measure_singleton_ne_zero G] with θ hθ i j h
    by_contra hij
    exact hθ i j hij h (measure_singleton _)
  have hval : ∀ᵐ θ ∂locations G, H (fun i => θ (c i)) = ∫⁻ w, ∫⁻ θ', Ψ (w,splice (height c) (θ,θ')) ∂locations G ∂weightPosterior ρ c := by
    filter_upwards [hinj] with θ hθ
    have h₀ : (Setoid.ker fun i => θ (c i)) = Setoid.ker c := Setoid.ext fun i j => hθ.eq_iff
    refine (lintegral_speciesPosterior ρ G _ (hF.comp measurable_prodMk_left)).trans ?_
    simp_rw [fillIn_eq_splice hc hθ]
    rw [h₀,blockLabels_eq hc]
    refine lintegral_congr fun w => lintegral_congr fun θ' => congrArg F (Prod.ext (funext fun i => ?_) rfl)
    exact (ite_eq_left (lt_height c i)).symm
  have hsm : Measurable fun q : (ℕ → S) × (ℕ → ℝ≥0∞) × (ℕ → S) => Ψ (q.2.1,splice (height c) (q.1,q.2.2)) :=
    hΨ.comp (measurable_snd.fst.prodMk ((measurable_splice _).comp (measurable_fst.prodMk measurable_snd.snd)))
  have hswap : ∫⁻ θ, ∫⁻ w, ∫⁻ θ', Ψ (w,splice (height c) (θ,θ')) ∂locations G ∂weightPosterior ρ c ∂locations G = ∫⁻ w, ∫⁻ θ, Ψ (w,θ) ∂locations G ∂weightPosterior ρ c := by
    have hm : Measurable fun q : (ℕ → S) × (ℕ → ℝ≥0∞) => ∫⁻ θ', Ψ (q.2,splice (height c) (q.1,θ')) ∂locations G := by
      have h : Measurable fun q : ((ℕ → S) × (ℕ → ℝ≥0∞)) × (ℕ → S) => Ψ (q.1.2,splice (height c) (q.1.1,q.2)) :=
        hsm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
      exact h.lintegral_prod_right'
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun w => ?_
    have h₂ : Measurable fun θ : ℕ → S => Ψ (w,θ) := hΨ.comp measurable_prodMk_left
    conv_rhs => rw [← map_splice_eq_locations G (height c),lintegral_map h₂ (measurable_splice _)]
    exact (lintegral_prod _ (h₂.comp (measurable_splice _)).aemeasurable).symm
  have hHθ : Measurable fun θ : ℕ → S => H fun i => θ (c i) := hH.comp hθ
  have hl : ∫⁻ z, pathWeight id z.1 c*H (fun i => z.2 (c i)) ∂ρ.prod (locations G) = pathProbability ρ c*∫⁻ θ, H (fun i => θ (c i)) ∂locations G :=
    lintegral_prod_mul hw.aemeasurable hHθ.aemeasurable
  have hr : ∫⁻ z, pathWeight id z.1 c*Ψ z ∂ρ.prod (locations G) = ∫⁻ w, pathWeight id w c*∫⁻ θ, Ψ (w,θ) ∂locations G ∂ρ := by
    have hm : Measurable fun z : (ℕ → ℝ≥0∞) × (ℕ → S) => pathWeight id z.1 c*Ψ z := (hw.comp measurable_fst).mul hΨ
    rw [lintegral_prod _ hm.aemeasurable]
    refine lintegral_congr fun w => ?_
    have h₂ : Measurable fun θ : ℕ → S => Ψ (w,θ) := hΨ.comp measurable_prodMk_left
    exact lintegral_const_mul (pathWeight id w c) h₂
  refine hl.trans (Eq.trans ?_ hr.symm)
  rw [lintegral_congr_ae hval,hswap]
  exact lintegral_weightPosterior ρ ((pathProbability_le h₁ c).trans_lt ENNReal.one_lt_top).ne hΨ.lintegral_prod_right'

/-- Theorem 14.18. The posterior distribution of a proper species sampling process, for a sample of any size. Size-biased order enters as the symmetry condition `SwapInvariant`, which is equivalent to Definition 14.12 by `isSizeBiased_iff` in `SizeBiased`. The number of species can be finite or infinite. -/
theorem species_posterior [StandardBorelSpace S] {ρ : Measure (ℕ → ℝ≥0∞)} [IsProbabilityMeasure ρ] (hs : SwapInvariant ρ id) (h₁ : ∀ᵐ w ∂ρ, ∑' i, w i = 1)
    (G : Measure S) [IsProbabilityMeasure G] [NullSingletonClass G] (n : ℕ) :
    IsPosterior (speciesLaw ρ G) (finiteExperiment fun _ : Fin n => sampleOnce S) (speciesPosterior ρ G n) := by
  let K : Kernel (ProbabilityMeasure S) (Fin n → S) := finiteExperiment fun _ : Fin n => sampleOnce S
  have hj {F : ProbabilityMeasure S × (Fin n → S) → ℝ≥0∞} (hF : Measurable F) :
      ∫⁻ P, ∫⁻ x, F (P,x) ∂K P ∂speciesLaw ρ G = ∑' c : Fin n → ℕ, ∫⁻ z, pathWeight id z.1 c*F (draw z,fun i => z.2 (c i)) ∂ρ.prod (locations G) := by
    unfold speciesLaw
    rw [lintegral_map hF.lintegral_kernel_prod_right' measurable_draw]
    exact species_joint_eq hs h₁ G hF
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' : Measurable fun p : ProbabilityMeasure S × (Fin n → S) => F (p.2,p.1) := hF.comp measurable_swap
  have hH : Measurable fun x : Fin n → S => ∫⁻ P, F (x,P) ∂speciesPosterior ρ G n x := hF.lintegral_kernel_prod_right'
  rw [Measure.lintegral_compProd hF,Measure.lintegral_bind K.aemeasurable hH.aemeasurable,lintegral_map hF measurable_swap]
  have hr : ∫⁻ p, F p.swap ∂(speciesLaw ρ G ⊗ₘ K) = ∫⁻ P, ∫⁻ x, F (x,P) ∂K P ∂speciesLaw ρ G := Measure.lintegral_compProd hF'
  refine (hj (hH.comp measurable_snd)).trans (Eq.trans (tsum_congr fun c => ?_) ((hj hF').symm.trans hr.symm))
  exact path_posterior_eq h₁ G hF c

end NonparametricBayes.SpeciesSampling
