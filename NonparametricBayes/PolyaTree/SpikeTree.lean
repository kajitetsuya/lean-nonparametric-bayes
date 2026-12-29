/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SlabSelection
public import NonparametricBayes.PolyaTree.SplitPosterior
public import NonparametricBayes.PolyaTree.EventDeviation
public import NonparametricBayes.PolyaTree.CastilloShapes

/-! # Spike-and-slab trees at one node
Castillo and Mismer, arXiv:1911.12106v2, proof of Theorem 2, PDF pp. 20 and 31–35. The splits are fair with a probability that depends on the depth, and otherwise they come from a thick slab. The posterior is averaged over samples from a law with bounded cell masses and decaying imbalances. A shallow split is close to the true one, and a deep split is fair. The bounds hold at every sample size, and they depend on the sampling law only through the constants of its class.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal unitInterval
namespace NonparametricBayes

/-- The prior laws of the splits, with the slab probability given at every depth. -/
def spikeTree (w : ℕ → I) (ν : Measure (Bool → ℝ)) (l : List Bool) : Measure (Bool → ℝ) := spikeSlab (w l.length) ν

theorem isProbabilityMeasure_spikeTree (w : ℕ → I) (ν : Measure (Bool → ℝ)) [IsProbabilityMeasure ν]
    (l : List Bool) :
    IsProbabilityMeasure (spikeTree w ν l) :=
      isProbabilityMeasure_spikeSlab (w l.length).2.1 (w l.length).2.2 ν
attribute [instance] isProbabilityMeasure_spikeTree

theorem interiorSplits_spikeTree (w : ℕ → I) {ν : Measure (Bool → ℝ)}
    (h : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) :
    InteriorSplits (spikeTree w ν) := fun l => spikeSlab_interior (w l.length) h

theorem length_routedLabels_eq_visits {n : ℕ} (y : TreeData n) (l : List Bool) :
    ((routedLabels y l).length:ℝ) = visits y l := by
  have h := congrArg (Nat.cast (R := ℝ)) (List.count_false_add_count_true (routedLabels y l))
  rw [Nat.cast_add,count_routedLabels_eq_visits,count_routedLabels_eq_visits,visits_add] at h
  exact h.symm

section Average

variable {ρ : List Bool → Measure (Bool → ℝ)} [∀ l, IsProbabilityMeasure (ρ l)] {n : ℕ}

/-- The averaged posterior law of one split. -/
theorem measure_bind_nodePosterior_eq (P : Measure (TreeData n)) (l : List Bool)
    {U : Set (Bool → ℝ)} (hU : MeasurableSet U) :
    (nodePosterior ρ n ∘ₘ P) {u | u l ∈ U} = ∫⁻ y, splitUpdate (ρ l) (routedLabels y l) U ∂P := by
  have hm : MeasurableSet {u : SplitArray | u l ∈ U} := measurable_pi_apply l hU
  rw [Measure.bind_apply hm (nodePosterior ρ n).aemeasurable]
  refine lintegral_congr fun y => ?_
  exact (measurePreserving_eval_infinitePi (fun l => splitUpdate (ρ l) (routedLabels y l)) l).measure_preimage
    hU.nullMeasurableSet

end Average

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {α c C : ℝ} {ν : Measure (Bool → ℝ)}
    [IsProbabilityMeasure ν] {n : ℕ} {w : ℕ → I}

theorem childMass_eq (P : Measure (ℕ → Bool)) (l : List Bool) (b : Bool) : childMass P l b = binaryMass P (b::l) := by
  rw [childMass,binaryMass,binaryCell_cons]
  rfl

omit [IsProbabilityMeasure P] in
theorem RegularPathTruth.child_pos (h : RegularPathTruth P α c C) (hc : 0 < c) (l : List Bool) (b : Bool) :
    0 < childMass P l b := by
  rw [childMass_eq]
  exact pos_of_mul_pos_left (hc.trans_le (h (b::l)).1.1) (by positivity)

/-- The averaged probability that a split is not fair. -/
theorem RegularPathTruth.deep_le (h : RegularPathTruth P α c C) (hc : 0 < c)
    (hν : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) (n : ℕ) (w : ℕ → I) (l : List Bool) :
    (nodePosterior (spikeTree w ν) n ∘ₘ sampleLaw P n) {u | u l ≠ fairSplit} ≤
      (ENNReal.ofReal (w l.length)/ENNReal.ofReal (1-w l.length))^(1/2:ℝ)*ENNReal.ofReal
        (exp (2*C^3*(n*(((2:ℝ)^(-α))^l.length)^2/2^l.length))) := by
  have hU : MeasurableSet ({fairSplit}ᶜ : Set (Bool → ℝ)) := (measurableSet_singleton _).compl
  have h₁ := measure_bind_nodePosterior_eq (ρ := spikeTree w ν) (sampleLaw P n) l hU
  change (nodePosterior (spikeTree w ν) n ∘ₘ sampleLaw P n) {u : SplitArray | u l ∈ ({fairSplit}ᶜ : Set (Bool → ℝ))} ≤ _
  rw [h₁]
  refine (lintegral_mono fun y => ?_).trans
      ((slab_expectation_le (h.child_pos hc l) (w l.length) hν n).trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)) _))
  · change splitUpdate (spikeSlab (w l.length) ν) (routedLabels y l) _ ≤ _
    rw [measure_splitUpdate_eq (w l.length).2.1 (w l.length).2.2 hν _ hU,Measure.dirac_apply' _ hU]
    simp only [indicator,mem_compl_iff,mem_singleton_iff,not_true_eq_false,ite_false,mul_zero,zero_add]
    exact mul_le_of_le_one_right' prob_le_one
  · obtain ⟨⟨h₂,h₃⟩,h₄⟩ := h l
    obtain ⟨h₅,_,h₆,h₇⟩ := (binaryFlow_binaryMass P).2 l
    let p := binaryMass P l
    let t := binaryTransition P l
    let e := ((2:ℝ)^(-α))^l.length
    have hp : 0 < p := pos_of_mul_pos_left (hc.trans_le h₂) (by positivity)
    have hC : 0 < C := hc.trans_le (h₂.trans h₃)
    have he : 0 ≤ e := by positivity
    rw [childMass_eq,childMass_eq,h₆,h₇]
    change (n:ℝ)*((p*(1-t)-p*t)^2/(2*(p*(1-t)+p*t))) ≤ 2*C^3*(n*e^2/2^l.length)
    have h₈ : (p*(1-t)-p*t)^2/(2*(p*(1-t)+p*t)) = 2*p*(t-1/2)^2 := by
      field_simp
      ring
    have h₉ : p ≤ C/2^l.length := (le_div_iff₀ (by positivity)).mpr h₃
    have h₀ : (t-1/2)^2 ≤ (C*e)^2 := sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hC.le he)];exact h₄)
    rw [h₈]
    calc _ ≤ (n:ℝ)*(2*(C/2^l.length)*(C*e)^2) := by gcongr
      _ = _ := by ring

theorem RegularPathTruth.binaryTransition_mem_Icc_two_mul (h : RegularPathTruth P α c C)
    (hc : 0 < c) (l : List Bool) :
    binaryTransition P l ∈ Icc (c/(2*C)) (1-c/(2*C)) := by
  obtain ⟨⟨h₂,h₃⟩,_⟩ := h l
  obtain ⟨_,_,h₆,h₇⟩ := (binaryFlow_binaryMass P).2 l
  have h₄ := (h (false::l)).1.1
  have h₅ := (h (true::l)).1.1
  let z := binaryMass P l*2^l.length
  have hC : 0 < C := hc.trans_le (h₂.trans h₃)
  have hz : 0 < z := hc.trans_le h₂
  rw [h₆,List.length_cons,pow_succ] at h₄
  rw [h₇,List.length_cons,pow_succ] at h₅
  have h₈ : c ≤ 2*(z*binaryTransition P l) := by simp only [z];linarith
  have h₉ : c ≤ 2*(z*(1-binaryTransition P l)) := by simp only [z];linarith
  have h₁₀ {x : ℝ} (hx : c ≤ 2*(z*x)) : c/(2*C) ≤ x := by
    have hx₀ : 0 < x := pos_of_mul_pos_right (by linarith) hz.le
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h₃ hx₀.le
    linarith
  exact ⟨h₁₀ h₈,by linarith [h₁₀ h₉]⟩

/-- The averaged deviation of one split, with a free confidence level `x`. -/
theorem RegularPathTruth.shallow_le (h : RegularPathTruth P α c C) (hc : 0 < c)
    (hν : ∀ᵐ p ∂ν, (∀ i, 0 < p i) ∧ ∑ i, p i = 1) {κ : ℝ} (hκ : 0 < κ) (ht : ThickSlab ν (c/(4*C)) κ)
    (hn : 0 < n) (l : List Bool) (hw : 0 < (w l.length:ℝ)) {x H D : ℝ} (hx : 0 < x) (hH : 0 < H) (hD : 0 ≤ D)
    (h₁ : H*√(2^l.length*x/n) ≤ 1) (h₂ : 4*C*H/c*√(2^l.length*x/n) ≤ c/(4*C)) :
    (nodePosterior (spikeTree w ν) n ∘ₘ sampleLaw P n)
      {u | (4*C*H/c+D)*√(2^l.length*x/n) < |u l false-binaryTransition P l|} ≤
      ENNReal.ofReal (4*exp (-(C*H^2*x/8))+2*√(n:ℝ)/(w l.length*κ*(c/(4*C)))*exp (1-c*D^2*x)) := by
  obtain ⟨⟨h₃,h₄⟩,_⟩ := h l
  obtain ⟨_,_,h₅,_⟩ := (binaryFlow_binaryMass P).2 l
  have hr := h.binaryTransition_mem_Icc_two_mul hc l
  let t := binaryTransition P l
  let p := binaryMass P l
  let e := √(2^l.length*x/n)
  let A := C*n/2^l.length
  have hC : 0 < C := hc.trans_le (h₃.trans h₄)
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h2 : (0:ℝ) < 2^l.length := by positivity
  have he : 0 < e := sqrt_pos.mpr (by positivity)
  have he₂ : e^2 = 2^l.length*x/n := sq_sqrt (by positivity)
  have hA : 0 < A := by positivity
  have hp₁ : c/2^l.length ≤ p := (div_le_iff₀ h2).mpr h₃
  have hp₂ : p ≤ C/2^l.length := (le_div_iff₀ h2).mpr h₄
  have hp₀ : 0 < p := (div_pos hc h2).trans_le hp₁
  have hη : 0 < c/(4*C) := by positivity
  have hη₂ : c/(2*C) = 2*(c/(4*C)) := by field_simp;norm_num
  have ht₁ : t ∈ Icc (2*(c/(4*C))) (1-2*(c/(4*C))) := by rw [← hη₂];exact hr
  have hq : binaryMass P (false::l) = p*t := h₅
  have hAt : A*(H*e)^2/8 = C*H^2*x/8 := by
    rw [mul_pow,he₂]
    simp only [A]
    field_simp
  have hs₁ : n*p ≤ A := by
    have := mul_le_mul_of_nonneg_left hp₂ hn₀.le
    simp only [A]
    calc _ ≤ _ := this
      _ = _ := by ring
  have hs₂ : n*binaryMass P (false::l) ≤ A := by
    rw [hq]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp₀.le ?_) hn₀.le) hs₁
    linarith [ht₁.2]
  let B₁ := {y : TreeData n | A*(H*e) ≤ |eventCount (binaryCell l) y-n*P.real (binaryCell l)|}
  let B₂ := {y : TreeData n | A*(H*e) ≤ |eventCount (binaryCell (false::l)) y-n*P.real (binaryCell (false::l))|}
  have hB₁ : (sampleLaw P n).real B₁ ≤ 2*exp (-(C*H^2*x/8)) := by
    rw [← hAt,← neg_div]
    exact event_count_deviation_le (measurableSet_binaryCell l) hs₁ (mul_pos hH he) h₁
  have hB₂ : (sampleLaw P n).real B₂ ≤ 2*exp (-(C*H^2*x/8)) := by
    rw [← hAt,← neg_div]
    exact event_count_deviation_le (measurableSet_binaryCell (false::l)) hs₂ (mul_pos hH he) h₁
  let U := {q : Bool → ℝ | (4*C*H/c+D)*e < |q false-t|}
  have hU : MeasurableSet U := measurableSet_lt measurable_const (by fun_prop)
  let E := 2*√(n:ℝ)/(w l.length*κ*(c/(4*C)))*exp (1-c*D^2*x)
  have hE : 0 ≤ E := by positivity
  have key (y : TreeData n) (hy : y ∉ B₁ ∪ B₂) : splitUpdate (spikeTree w ν l) (routedLabels y l) U ≤ ENNReal.ofReal E := by
    rw [Set.mem_union,not_or] at hy
    let m := visits y l
    let k := visits y (false::l)
    have h₆ : |m-n*p| < A*(H*e) := not_le.mp hy.1
    have h₇ : |k-n*(p*t)| < A*(H*e) := by
      rw [← hq]
      exact not_le.mp hy.2
    have h₈ : C*(H*e) ≤ c/2 := by
      have h₉ : 4*C*H/c*e = 4*(C*(H*e))/c := by ring
      have h₁₀ : c/(4*C) ≤ 1/2 := by linarith [ht₁.1,ht₁.2]
      have h₁₁ : 4*(C*(H*e))/c ≤ 1/2 := by rw [← h₉];exact h₂.trans h₁₀
      rw [div_le_iff₀ hc] at h₁₁
      linarith
    have hAe : A*(H*e) = n/2^l.length*(C*(H*e)) := by simp only [A];ring
    have hm : c/2*(n/2^l.length) ≤ m := by
      have h₉ : n/2^l.length*(C*(H*e)) ≤ n/2^l.length*(c/2) := mul_le_mul_of_nonneg_left h₈ (by positivity)
      have h₁₀ : n*(c/2^l.length) ≤ n*p := mul_le_mul_of_nonneg_left hp₁ hn₀.le
      have h₁₁ : n*(c/2^l.length) = n/2^l.length*c := by ring
      linarith [(abs_lt.mp h₆).1]
    have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hm
    have hlen : ((routedLabels y l).length:ℝ) = m := length_routedLabels_eq_visits y l
    have hcount : ((routedLabels y l).count false:ℝ) = k := count_routedLabels_eq_visits y l false
    have hpos : 0 < (routedLabels y l).length := Nat.cast_pos.mp (hlen ▸ hm₀)
    have hdev : |k/m-t| ≤ 4*C*H/c*e := by
      have h₉ : k/m-t = ((k-n*(p*t))-t*(m-n*p))/m := by field_simp;ring
      rw [h₉,abs_div,abs_of_pos hm₀,div_le_iff₀ hm₀]
      have h₁₀ : |t*(m-n*p)| ≤ A*(H*e) := by
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h₆.le
        rw [abs_le]
        constructor <;> linarith [ht₁.1,ht₁.2]
      refine ((abs_sub _ _).trans (add_le_add h₇.le h₁₀)).trans ?_
      calc _ = 4*C*H/c*e*(c/2*(n/2^l.length)) := by rw [hAe];field_simp;ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
    have hrange : k/m ∈ Icc (c/(4*C)) (1-c/(4*C)) := by
      have := abs_le.mp (hdev.trans h₂)
      exact ⟨by linarith [ht₁.1],by linarith [ht₁.2]⟩
    have hz := measure_splitUpdate_le (ρ := spikeTree w ν l) (interiorSplits_spikeTree w hν l)
      (thickSlab_spikeSlab (w l.length).2.1 ht) hη (mul_pos hw hκ) hpos
      (by rw [hlen,hcount];exact hrange) (t := D*e) (by positivity)
    rw [hlen,hcount] at hz
    refine (measure_mono ?_).trans (hz.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro q hq'
      change D*e < |q false-k/m|
      have h₉ : (4*C*H/c+D)*e < |q false-t| := hq'
      have h₁₀ : |q false-t| ≤ |q false-k/m|+|k/m-t| := abs_sub_le _ _ _
      linarith
    · have hmn : m ≤ n := by
        rw [← hlen]
        refine Nat.cast_le.mpr ((List.length_filterMap_le _ _).trans_eq ?_)
        simp
      refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hmn) two_pos.le)
        (by positivity)) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
      have h₉ : c*D^2*x = 2*(c/2*(n/2^l.length))*(D*e)^2 := by
        rw [mul_pow,he₂]
        field_simp
      have h₁₀ : 2*(c/2*(n/2^l.length))*(D*e)^2 ≤ 2*m*(D*e)^2 := by gcongr
      linarith
  have hBm : MeasurableSet (B₁ ∪ B₂) := by
    have hv (E : Set (ℕ → Bool)) (hE : MeasurableSet E) : Measurable (eventCount (n := n) E) :=
      Finset.measurable_sum _ fun i _ => (measurable_one.indicator hE).comp (measurable_pi_apply i)
    exact (measurableSet_le measurable_const (((hv _ (measurableSet_binaryCell l)).sub_const _).norm)).union
      (measurableSet_le measurable_const (((hv _ (measurableSet_binaryCell (false::l))).sub_const _).norm))
  change (nodePosterior (spikeTree w ν) n ∘ₘ sampleLaw P n) {u : SplitArray | u l ∈ U} ≤ _
  rw [measure_bind_nodePosterior_eq (sampleLaw P n) l hU]
  calc _ ≤ ∫⁻ y, (B₁ ∪ B₂).indicator 1 y+ENNReal.ofReal E ∂sampleLaw P n := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ B₁ ∪ B₂
        · rw [indicator_of_mem hy]
          exact prob_le_one.trans le_self_add
        · rw [indicator_of_notMem hy,zero_add]
          exact key y hy
    _ = sampleLaw P n (B₁ ∪ B₂)+ENNReal.ofReal E := by
        rw [lintegral_add_right _ measurable_const,lintegral_indicator_one hBm,lintegral_const,measure_univ,mul_one]
    _ ≤ ENNReal.ofReal (4*exp (-(C*H^2*x/8)))+ENNReal.ofReal E := by
        refine add_le_add_left ?_ _
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans ?_)
        linarith
    _ = _ := (ENNReal.ofReal_add (by positivity) hE).symm

end NonparametricBayes
