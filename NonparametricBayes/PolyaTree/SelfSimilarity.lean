/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.SpikeTreeTheorem
public import NonparametricBayes.PolyaTree.PathSupremum
public import NonparametricBayes.PolyaTree.TreeTails

/-! # Self-similar densities
Castillo and Mismer, arXiv:1911.12106v2, (31), p. 14 of the PDF. The projection at level `j` is the dyadic conditional mean, which includes the constant function that the display in the paper leaves out. A self-similar density has a large Haar coefficient, and so an unequal split, in every block of a fixed number of levels from the starting level on.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology
namespace NonparametricBayes

/-- The mean of the density over the cell of depth `j`. -/
def dyadicMean (P : Measure (ℕ → Bool)) (j : ℕ) (x : ℕ → Bool) : ℝ := 2^j*binaryMass P (pathNode x j)

/-- The error of the projection at level `j` is at least of order `2^(-jα)` from the starting level on. -/
def SelfSimilar {X : Type*} [MeasurableSpace X] (μ : Measure X) (code : X → ℕ → Bool) (f : X → ℝ) (α ε : ℝ) (j₀ : ℕ) : Prop :=
  ∀ j ≥ j₀, ENNReal.ofReal (ε*((2:ℝ)^(-α))^j) ≤ eLpNorm (fun x => f x-dyadicMean ((profileLaw μ f).map code) j (code x)) ∞ μ

theorem measurable_dyadicMean (P : Measure (ℕ → Bool)) (j : ℕ) : Measurable (dyadicMean P j) := by
  have h : dyadicMean P j = fun x => ∑ l ∈ binaryLevel j, (binaryCell l).indicator (fun _ => 2^j*binaryMass P l) x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (pathNode x j)
        (mem_binaryLevel_iff_length_eq.mpr (length_pathNode_eq x j)) fun l hl hn => ?_]
    · refine (indicator_of_mem ?_ _).symm
      change pathNode x (pathNode x j).length = _
      rw [length_pathNode_eq]
    · refine indicator_of_notMem (fun h => hn ?_) _
      change pathNode x l.length = l at h
      rw [← h,mem_binaryLevel_iff_length_eq.mp hl]
  rw [h]
  exact Finset.measurable_fun_sum _ fun l _ => measurable_const.indicator (measurableSet_binaryCell l)

variable {P : Measure (ℕ → Bool)} [IsProbabilityMeasure P] {α c C : ℝ}

theorem abs_dyadicMean_eq (hP : ∀ l, 0 < binaryMass P l) (j : ℕ) (x : ℕ → Bool) :
    |dyadicMean P (j+1) x-dyadicMean P j x| = 2*dyadicMean P j x*|binaryTransition P (pathNode x j)-1/2| := by
  let l := pathNode x j
  have h₀ := hP l
  have h₁ : binaryMass P (false::l) = binaryMass P l*binaryTransition P l := by
    rw [binaryTransition]
    field_simp
  have h₂ : binaryMass P (true::l) = binaryMass P l*(1-binaryTransition P l) := by
    have := binaryMass_add P l
    rw [h₁] at this
    linarith
  have h₃ : 0 ≤ 2*dyadicMean P j x := by
    have : 0 < binaryMass P (pathNode x j) := h₀
    unfold dyadicMean
    positivity
  rw [← abs_of_nonneg h₃,← abs_mul]
  change |2^(j+1)*binaryMass P (x j::l)-2^j*binaryMass P l| = |2*(2^j*binaryMass P l)*(binaryTransition P l-1/2)|
  cases x j
  · rw [h₁]
    congr 1
    ring
  · rw [h₂,← abs_neg]
    congr 1
    ring

/-- The projection is the constant function plus the Haar terms above level `j`. -/
theorem dyadicMean_eq (j : ℕ) (x : ℕ → Bool) :
    dyadicMean P j x = 1+∑ i ∈ Finset.range j, haarMass (binaryMass P) (pathNode x i)*((√2)^i*if x i then -1 else 1) := by
  induction j with
  | zero => simp [dyadicMean,pathNode,(binaryFlow_binaryMass P).1]
  | succ j ih =>
    rw [Finset.sum_range_succ,← add_assoc,← ih]
    have hs : (√2)^j*(√2)^j = 2^j := by rw [← mul_pow,mul_self_sqrt two_pos.le]
    have h := binaryMass_add P (pathNode x j)
    rw [dyadicMean,dyadicMean,haarMass,length_pathNode_eq,pathNode]
    have e (d s : ℝ) : (√2)^j*d*((√2)^j*s) = 2^j*(d*s) := by rw [← hs]; ring
    rw [e,← h,pow_succ]
    cases x j
    · simp
      ring
    · simp
      ring

/-- If no split in a block of levels is unequal enough, the projection error is small at every deeper level. -/
theorem abs_dyadicMean_le (h : RegularPathTruth P α c C) (hα : 0 < α) (hc : 0 < c) (hC : 0 ≤ C)
    {j k : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hk : 2*C^2*((2:ℝ)^(-α))^k/(1-(2:ℝ)^(-α)) ≤ ε/4)
    (hs : ∀ l : List Bool, j ≤ l.length → l.length < j+k → |binaryTransition P l-1/2| ≤ ε/(8*(C+1)*(k+1))*((2:ℝ)^(-α))^l.length)
    (x : ℕ → Bool) (m : ℕ) : |dyadicMean P (j+m) x-dyadicMean P j x| ≤ ε/2*((2:ℝ)^(-α))^j := by
  obtain ⟨hb₀,hb₁⟩ : (2:ℝ)^(-α) ∈ Ioo (0:ℝ) 1 := dyadic_decay_mem_Ioo hα
  let b := (2:ℝ)^(-α)
  have hb₂ : 0 < 1-b := sub_pos.mpr hb₁
  have hp (l : List Bool) : 0 < binaryMass P l := pos_of_mul_pos_left (hc.trans_le (h l).1.1) (by positivity)
  have hM (i : ℕ) : 0 ≤ dyadicMean P i x ∧ dyadicMean P i x ≤ C := by
    have h₁ := (h (pathNode x i)).1.2
    rw [length_pathNode_eq,mul_comm] at h₁
    exact ⟨mul_nonneg (by positivity) (hp _).le,h₁⟩
  let g := fun i : ℕ => if i < k then ε/(4*(k+1))*b^j else 2*C^2*b^j*b^i
  have hg (i : ℕ) : |dyadicMean P (j+i+1) x-dyadicMean P (j+i) x| ≤ g i := by
    rw [abs_dyadicMean_eq hp]
    have h₁ := hM (j+i)
    by_cases hi : i < k
    · have h₂ :=
        hs (pathNode x (j+i)) (by rw [length_pathNode_eq]; lia) (by rw [length_pathNode_eq]; lia)
      rw [length_pathNode_eq] at h₂
      have h₃ : b^(j+i) ≤ b^j := pow_le_pow_of_le_one hb₀.le hb₁.le (Nat.le_add_right _ _)
      simp only [g,ite_eq_left hi]
      calc _ ≤ 2*(C+1)*(ε/(8*(C+1)*(k+1))*b^j) := by
            refine mul_le_mul (by linarith) (h₂.trans ?_) (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left h₃ (by positivity)
        _ = _ := by
            field_simp
            ring
    · have h₂ := (h (pathNode x (j+i))).2
      rw [length_pathNode_eq] at h₂
      simp only [g,ite_eq_right hi]
      calc _ ≤ 2*C*(C*b^(j+i)) := mul_le_mul (by linarith) h₂ (abs_nonneg _) (by positivity)
        _ = _ := by rw [pow_add]; ring
  have h₁ : |dyadicMean P (j+m) x-dyadicMean P j x| ≤ ∑ i ∈ Finset.range m, g i := by
    have e := Finset.sum_range_sub (fun i => dyadicMean P (j+i) x) m
    rw [add_zero] at e
    rw [← e]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hg i)
  refine h₁.trans ?_
  have hj : 0 ≤ b^j := by positivity
  have h₂ : ∑ i ∈ Finset.range m, g i ≤ ∑ i ∈ Finset.range k, ε/(4*(k+1))*b^j+∑ i ∈ Finset.range m, 2*C^2*b^j*(b^k*b^i) := by
    have hd (i : ℕ) : g i ≤ (if i < k then ε/(4*(k+1))*b^j else 0)+if k ≤ i then 2*C^2*b^j*b^i else 0 := by
      by_cases hi : i < k
      · simp only [g,ite_eq_left hi,ite_eq_right (not_le.mpr hi),add_zero,le_refl]
      · simp only [g,ite_eq_right hi,ite_eq_left (not_lt.mp hi),zero_add,le_refl]
    refine (Finset.sum_le_sum fun i _ => hd i).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) fun _ _ _ => by positivity
    · rw [← Finset.sum_filter]
      rcases le_total m k with hm | hm
      · rw [Finset.sum_eq_zero fun i hi => ?_]
        · positivity
        · have := Finset.mem_filter.mp hi
          have := Finset.mem_range.mp this.1
          lia
      · have hsub : (Finset.range m).filter (k ≤ ·) ⊆ (Finset.range m).image (k+·) := fun i hi => by
          have h' := Finset.mem_filter.mp hi
          have := Finset.mem_range.mp h'.1
          exact Finset.mem_image.mpr ⟨i-k,Finset.mem_range.mpr (by lia),by lia⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
        rw [Finset.sum_image fun _ _ _ _ h => Nat.add_left_cancel h]
        exact Finset.sum_le_sum fun i _ => le_of_eq (by rw [pow_add])
  have h₃ : ∑ i ∈ Finset.range m, b^i ≤ 1/(1-b) := by
    rw [one_div,← tsum_geometric_of_lt_one hb₀.le hb₁]
    exact (summable_geometric_of_lt_one hb₀.le hb₁).sum_le_tsum _ fun _ _ => by positivity
  refine h₂.trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have e₁ : ∑ i ∈ Finset.range m, 2*C^2*b^j*(b^k*b^i) = 2*C^2*b^j*b^k*∑ i ∈ Finset.range m, b^i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₄ : (k:ℝ)*(ε/(4*(k+1))*b^j) ≤ ε/4*b^j := by
    have : (k:ℝ)*(ε/(4*(k+1))) ≤ ε/4 := by
      rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [k.cast_nonneg (α := ℝ)]
    calc _ = (k:ℝ)*(ε/(4*(k+1)))*b^j := by ring
      _ ≤ _ := by gcongr
  have h₅ : 2*C^2*b^j*b^k*∑ i ∈ Finset.range m, b^i ≤ ε/4*b^j := by
    calc _ ≤ 2*C^2*b^j*b^k*(1/(1-b)) := by gcongr
      _ = 2*C^2*b^k/(1-b)*b^j := by ring
      _ ≤ _ := by gcongr
  rw [e₁]
  linarith

/-- The dyadic means converge to the density almost everywhere. -/
theorem ae_tendsto_dyadicMean {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {code : X → ℕ → Bool} {f : X → ℝ}
    (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool) (hf : IsUnitDensity μ f) :
    ∀ᵐ x ∂μ, Tendsto (fun j => dyadicMean ((profileLaw μ f).map code) j (code x)) atTop (𝓝 (f x)) := by
  have hi := hf.isProbabilityMeasure_profileLaw
  have hp : IsProbabilityMeasure ((profileLaw μ f).map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have ha : profileLaw μ f ≪ μ := withDensity_absolutelyContinuous _ _
  have hb : (profileLaw μ f).map code ≪ uniformPaths Bool := by
    rw [← hμ]
    exact ha.map hc
  have h₁ := ae_tendsto_two_pow_mul_binaryMass hb
  rw [← hμ] at h₁
  filter_upwards [ae_of_ae_map hc.aemeasurable h₁,rnDeriv_generating_map_ae_eq hc hg ha,
    Measure.rnDeriv_withDensity μ (f := fun x => ENNReal.ofReal (f x)) hf.1.ennreal_ofReal,hf.2.1] with x hx h₂ h₃ h₄
  change (profileLaw μ f).rnDeriv μ x = _ at h₃
  rw [← h₂,h₃,ENNReal.toReal_ofReal h₄] at hx
  exact hx

/-- A self-similar density has an unequal split in every block of a fixed number of levels. -/
theorem SelfSimilar.exists_split {X : Type*} [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {code : X → ℕ → Bool}
    (hc : Measurable code) (hg : mX = MeasurableSpace.pi.comap code) (hμ : μ.map code = uniformPaths Bool)
    (hα : 0 < α) (hc₀ : 0 < c) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ ζ > (0:ℝ), ∀ (f : X → ℝ) (j₀ : ℕ), IsUnitDensity μ f → RegularPathTruth ((profileLaw μ f).map code) α c C →
      SelfSimilar μ code f α ε j₀ → ∀ j ≥ j₀, ∃ l : List Bool, j ≤ l.length ∧ l.length < j+k ∧
        ζ*((2:ℝ)^(-α))^l.length < |binaryTransition ((profileLaw μ f).map code) l-1/2| := by
  obtain ⟨hb₀,hb₁⟩ : (2:ℝ)^(-α) ∈ Ioo (0:ℝ) 1 := dyadic_decay_mem_Ioo hα
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 2*C^2*((2:ℝ)^(-α))^k/(1-(2:ℝ)^(-α)) < ε/4 := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb₀.le hb₁).const_mul (2*C^2)).div_const (1-(2:ℝ)^(-α))
    rw [mul_zero,zero_div] at h
    exact (h.eventually (gt_mem_nhds (by positivity))).exists
  refine ⟨k,ε/(8*(C+1)*(k+1)),by positivity,fun f j₀ hf hP hs j hj => ?_⟩
  by_contra hn
  push Not at hn
  have hi := hf.isProbabilityMeasure_profileLaw
  have hp : IsProbabilityMeasure ((profileLaw μ f).map code) := ⟨by rw [Measure.map_apply hc .univ,preimage_univ,measure_univ]⟩
  have h₁ := abs_dyadicMean_le hP hα hc₀ hC hε.le hk.le hn
  have h₂ : ∀ᵐ x ∂μ, ‖f x-dyadicMean ((profileLaw μ f).map code) j (code x)‖ ≤ ε/2*((2:ℝ)^(-α))^j := by
    filter_upwards [ae_tendsto_dyadicMean hc hg hμ hf] with x hx
    rw [norm_eq_abs]
    have hj : Tendsto (fun m : ℕ => j+m) atTop atTop := tendsto_atTop_mono (fun m => Nat.le_add_left m j) tendsto_id
    exact le_of_tendsto ((hx.comp hj).sub_const _).abs (Eventually.of_forall fun m => h₁ (code x) m)
  have h₃ := hs j hj
  have h₄ : AEStronglyMeasurable (fun x => f x-dyadicMean ((profileLaw μ f).map code) j (code x)) μ :=
    (hf.1.sub ((measurable_dyadicMean _ j).comp hc)).aestronglyMeasurable
  rw [eLpNorm_exponent_top h₄] at h₃
  replace h₃ := h₃.trans (eLpNormEssSup_le_of_ae_bound h₂)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₃
  have : 0 < ε*((2:ℝ)^(-α))^j := by positivity
  linarith

end NonparametricBayes
