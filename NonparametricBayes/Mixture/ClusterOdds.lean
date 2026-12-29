/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.GroupEvidence
public import NonparametricBayes.Mixture.ClusterPosterior

/-! # The posterior odds of too many clusters
Ascolani, Lijoi, Rebaudo, and Zanella, arXiv:2205.12924v1, the proof of Theorem 1. The observations are independent, and the group J i of observation i is fixed. The posterior probability of the true number of groups is close to one with a large probability. The bound is explicit, and it depends on the groups only through their sizes.
-/
@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped ENNReal Nat Classical
namespace NonparametricBayes.ClusterOdds
open BlockSums PartitionSums GroupBounds BlockMeans ShiftKernel GroupEvidence ClusterPosterior ConcentrationRatio

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : ℝ → ℝ} {a b m M H : ℝ} {τ : κ → ℝ} {J : ι → κ} {Q : Measure ℝ}

/-- The law of independent observations from the groups J i. -/
def groupLaw (g : ℝ → ℝ) (τ : κ → ℝ) (J : ι → κ) : Measure (ι → ℝ) := Measure.pi fun i => law g (τ (J i))

/-- The likelihoods of the observations. -/
def likelihood (g : ℝ → ℝ) (x : ι → ℝ) (i : ι) (θ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (g (x i-θ))

/-- No observation is close to the right end of the support of its group. -/
def inner (a b u : ℝ) (τ : κ → ℝ) (J : ι → κ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Set.Icc (τ (J i)+a) (τ (J i)+b-u)}

omit [Fintype κ] in
theorem measurableSet_inner (u : ℝ) : MeasurableSet (inner a b u τ J) := by
  have : inner a b u τ J = ⋂ i, {x | x i ∈ Set.Icc (τ (J i)+a) (τ (J i)+b-u)} := by
    ext x
    simp [inner]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Icc

/-- The posterior odds of more than t clusters. -/
def odds (π₀ : Measure ℝ) (g : ℝ → ℝ) (Q : Measure ℝ) (t : ℕ) (x : ι → ℝ) : ℝ≥0∞ :=
  (∑ k ∈ range (Fintype.card ι-t), evidence π₀ (likelihood g x) Q (t+1+k))/evidence π₀ (likelihood g x) Q t

/-- The lower bound for one group, up to the reference value. -/
def level (L c H m : ℝ) (n : ℕ) (u : ℝ) : ℝ := L*(c*(n*u))*Real.exp (-(2*(H*u/m)*n))

omit [Fintype κ] in
/-- The odds in terms of the likelihood ratios. -/
theorem evidence_ratios_eq [IsProbabilityMeasure Q] (h : Kernel g a b m M H) (π₀ : Measure ℝ)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ support a b (τ (J i))) (s : ℕ) :
    evidence π₀ (likelihood g x) Q s = (∏ i, ENNReal.ofReal (g (x i-τ (J i))))*(concentration π₀ (Fintype.card ι) s*(blocks (weight (ratios g τ J x) Q) s univ/(s ! : ℝ≥0∞))) := by
  rw [evidence,partitionSum_div]
  change _*(blocks (weight (fun i θ => ENNReal.ofReal (g (x i-θ))) Q) s univ/_) = _
  rw [blocks_eq h hx,div_eq_mul_inv,div_eq_mul_inv]
  ring

/-- The mean of the posterior odds on the event that no observation is close to the right end. -/
theorem lintegral_restrict_groupLaw_le [IsProbabilityMeasure Q] [Nonempty κ]
    (h : Kernel g a b m M H) {η U L r u c C β ε δ G : ℝ} {p : ℝ → ℝ} (hη : 0 < η)
      (hs : Separated a b η τ) (hU : 0 ≤ U) (hQU : Q ≤ ENNReal.ofReal U • volume)
    (hQ : ∀ j, Thick Q L r (τ j)) (hL : 0 < L) (hu : 0 < u) (hr : u ≤ r) (hH : H*u ≤ m/2) (hc : 0 < c) (hJ : ∀ j, 0 < count J univ j) (hcount : ∀ j, c*Fintype.card ι ≤ count J univ j)
    (hp : Prior p β ε δ C) (hC : constant κ (max (1-m*η) 0) (2*U/m) ≤ C) {n : ℕ} (hn : 0 < n) (hι : Fintype.card ι = n+1)
    (hG : 0 ≤ G) (hsum : ∀ R : ℕ, ∑ k ∈ range R, ENNReal.ofReal (C^(k+1)*(((Fintype.card κ)! : ℝ)/(Fintype.card κ+1+k)!))*concentration (priorLaw p) (n+1) (Fintype.card κ+1+k) ≤ ENNReal.ofReal (G*((harmonic n : ℝ))⁻¹)*concentration (priorLaw p) (n+1) (Fintype.card κ)) :
    ∫⁻ x in inner a b u τ J, odds (priorLaw p) g Q (Fintype.card κ) x ∂groupLaw g τ J ≤ ENNReal.ofReal (G*((harmonic n : ℝ))⁻¹*(C/level L c H m (Fintype.card ι) u)^Fintype.card κ) := by
  have hm := h.pos
  have hC₀ := hp.moment_nonneg
  set t := Fintype.card κ with ht
  have ht₀ : 0 < t := Fintype.card_pos
  have hlaw (i : ι) : IsProbabilityMeasure (law g (τ (J i))) := h.isProbabilityMeasure_law _
  set A : ℕ → ℝ≥0∞ := fun s => concentration (priorLaw p) (n+1) s
  have hA (s : ℕ) (hs : 0 < s) : A s ≠ 0 ∧ A s ≠ ∞ := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    refine ⟨concentration_ne_zero hp hn s,?_⟩
    change concentration (priorLaw p) (n+1) (s+1) ≠ ∞
    rw [concentration_eq hp]
    exact ENNReal.ofReal_ne_top
  have hv : 0 < level L c H m (Fintype.card ι) u := by
    have : (0 : ℝ) < Fintype.card ι := by rw [hι]; positivity
    unfold level
    positivity
  set v := level L c H m (Fintype.card ι) u
  set F := ENNReal.ofReal (reference J univ)
  have hF : F ≠ 0 := (ENNReal.ofReal_pos.mpr (reference_pos _)).ne'
  have hF' : F ≠ ∞ := ENNReal.ofReal_ne_top
  set V := ENNReal.ofReal (v^t)
  have hV : V ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hv _)).ne'
  have hV' : V ≠ ∞ := ENNReal.ofReal_ne_top
  let B : ℕ → (ι → ℝ) → ℝ≥0∞ := fun s x => blocks (weight (ratios g τ J x) Q) s univ
  let d : ℕ → ℝ := fun k => (t ! : ℝ)/(t+1+k)!
  have hd (k : ℕ) : 0 ≤ d k := by positivity
  have mB (s : ℕ) : Measurable (B s) := measurable_blocks (h := fun i y θ => shiftRatio g (τ (J i)) y θ) (fun i => h.measurable_ratio _) s univ
  -- the bound for each data set
  have h₁ : ∀ x ∈ inner a b u τ J, odds (priorLaw p) g Q t x ≤ (A t*(V*F))⁻¹*∑ k ∈ range (Fintype.card ι-t), A (t+1+k)*ENNReal.ofReal (d k)*B (t+1+k) x := by
    intro x hx
    have hx' : ∀ i, x i ∈ support a b (τ (J i)) := fun i => ⟨(hx i).1,by linarith [(hx i).2]⟩
    set P := ∏ i, ENNReal.ofReal (g (x i-τ (J i)))
    have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (hm.trans_le (h.lower _ ⟨by linarith [(hx' i).1],by linarith [(hx' i).2]⟩))).ne'
    have hP' : P ≠ ∞ := ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
    have ht! : (t ! : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h₂ : V*F ≤ B t x := by
      have := blocks_ge (Q := Q) h hQ hL.le hu hr hH hc.le hJ hcount hx
      have e : ENNReal.ofReal (v^t*reference J univ) = V*F := ENNReal.ofReal_mul (pow_nonneg hv.le _)
      exact e.symm.le.trans this
    rw [odds]
    simp only [evidence_ratios_eq h (priorLaw p) hx']
    rw [← mul_sum,ENNReal.mul_div_mul_left _ _ hP hP',hι]
    change (∑ k ∈ range (n+1-t), A (t+1+k)*(B (t+1+k) x/((t+1+k)! : ℝ≥0∞)))/(A t*(B t x/(t ! : ℝ≥0∞))) ≤ _
    have e₁ (k : ℕ) : A (t+1+k)*(B (t+1+k) x/((t+1+k)! : ℝ≥0∞)) = (t ! : ℝ≥0∞)⁻¹*(A (t+1+k)*ENNReal.ofReal (d k)*B (t+1+k) x) := by
      have : ENNReal.ofReal (d k) = (t ! : ℝ≥0∞)/((t+1+k)! : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
      rw [this,div_eq_mul_inv,div_eq_mul_inv]
      calc _ = 1*(A (t+1+k)*(B (t+1+k) x*((t+1+k)! : ℝ≥0∞)⁻¹)) := (one_mul _).symm
        _ = ((t ! : ℝ≥0∞)⁻¹*(t ! : ℝ≥0∞))*(A (t+1+k)*(B (t+1+k) x*((t+1+k)! : ℝ≥0∞)⁻¹)) := by rw [ENNReal.inv_mul_cancel ht! (ENNReal.natCast_ne_top _)]
        _ = _ := by ring
    rw [sum_congr rfl fun k _ => e₁ k,← mul_sum,show A t*(B t x/(t ! : ℝ≥0∞)) = (t ! : ℝ≥0∞)⁻¹*(A t*B t x) by rw [div_eq_mul_inv]; ring,
      ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) (ENNReal.inv_ne_top.mpr ht!),div_eq_mul_inv,mul_comm]
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr (mul_le_mul' le_rfl h₂)) le_rfl
  have hD : A t*(V*F) ≠ 0 := mul_ne_zero (hA t ht₀).1 (mul_ne_zero hV hF)
  have hD' : A t*(V*F) ≠ ∞ := ENNReal.mul_ne_top (hA t ht₀).2 (ENNReal.mul_ne_top hV' hF')
  -- the means of the sums over the partitions
  have h₃ (s : ℕ) : ∫⁻ x, B s x ∂groupLaw g τ J ≤ ENNReal.ofReal (C^s)*F := by
    have e := lintegral_blocks (Q := Q) (μ := fun i => law g (τ (J i))) (h := fun i y θ => shiftRatio g (τ (J i)) y θ) (fun i => h.measurable_ratio _) s
    change ∫⁻ x, blocks (weight (fun i => shiftRatio g (τ (J i)) (x i)) Q) s univ ∂Measure.pi (fun i => law g (τ (J i))) ≤ _
    rw [e]
    simp only [h.lintegral_ratio]
    refine (blocks_mean_le (Q := Q) (J := J) (ρ := fun j => overlap g a b (τ j)) (U := 2*U/m)
        (fun j => h.measurable_overlap _) (fun j θ => overlap_nonneg _ _) (le_max_right _ _)
          (max_lt (by linarith [mul_pos hm hη]) one_pos) (h.dichotomy hη hs) (by positivity)
            (fun j k => h.lintegral_ofReal_overlap_le_two hU hQU (τ j) k) s).trans ?_
    refine mul_le_mul' ?_ le_rfl
    rw [ENNReal.ofReal_pow hC₀]
    exact pow_le_pow_left (ENNReal.ofReal_le_ofReal hC) s
  calc ∫⁻ x in inner a b u τ J, odds (priorLaw p) g Q t x ∂groupLaw g τ J
      ≤ ∫⁻ x in inner a b u τ J, (A t*(V*F))⁻¹*∑ k ∈ range (Fintype.card ι-t), A (t+1+k)*ENNReal.ofReal (d k)*B (t+1+k) x ∂groupLaw g τ J := lintegral_mono_ae ((ae_restrict_iff' (measurableSet_inner u)).mpr (Filter.Eventually.of_forall h₁))
    _ ≤ ∫⁻ x, (A t*(V*F))⁻¹*∑ k ∈ range (Fintype.card ι-t), A (t+1+k)*ENNReal.ofReal (d k)*B (t+1+k) x ∂groupLaw g τ J := setLIntegral_le_lintegral _ _
    _ = (A t*(V*F))⁻¹*∑ k ∈ range (Fintype.card ι-t), A (t+1+k)*ENNReal.ofReal (d k)*∫⁻ x, B (t+1+k) x ∂groupLaw g τ J := by
        have m₁ : Measurable fun x => ∑ k ∈ range (Fintype.card ι-t), A (t+1+k)*ENNReal.ofReal (d k)*B (t+1+k) x := Finset.measurable_fun_sum _ fun k _ => (mB _).const_mul _
        rw [lintegral_const_mul _ m₁,lintegral_finsetSum _ fun k _ => (mB _).const_mul _]
        congr 1
        exact sum_congr rfl fun k _ => lintegral_const_mul _ (mB _)
    _ ≤ (A t*(V*F))⁻¹*∑ k ∈ range (Fintype.card ι-t), A (t+1+k)*ENNReal.ofReal (d k)*(ENNReal.ofReal (C^(t+1+k))*F) := mul_le_mul' le_rfl (sum_le_sum fun k _ => mul_le_mul' le_rfl (h₃ _))
    _ = (A t*(V*F))⁻¹*(ENNReal.ofReal (C^t)*F*∑ k ∈ range (Fintype.card ι-t), ENNReal.ofReal (C^(k+1)*d k)*A (t+1+k)) := by
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [show t+1+k = t+(k+1) by ring,pow_add,ENNReal.ofReal_mul (pow_nonneg hC₀ _),ENNReal.ofReal_mul (pow_nonneg hC₀ _)]
        ring
    _ ≤ (A t*(V*F))⁻¹*(ENNReal.ofReal (C^t)*F*(ENNReal.ofReal (G*((harmonic n : ℝ))⁻¹)*A t)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl (hsum _))
    _ = ENNReal.ofReal (C^t)*ENNReal.ofReal (G*((harmonic n : ℝ))⁻¹)*V⁻¹*((A t*(V*F))⁻¹*(A t*(V*F)))  := by
        have hVV : V⁻¹*V = 1 := ENNReal.inv_mul_cancel hV hV'
        calc _ = 1*((A t*(V*F))⁻¹*(ENNReal.ofReal (C^t)*F*(ENNReal.ofReal (G*((harmonic n : ℝ))⁻¹)*A t))) := (one_mul _).symm
          _ = (V⁻¹*V)*((A t*(V*F))⁻¹*(ENNReal.ofReal (C^t)*F*(ENNReal.ofReal (G*((harmonic n : ℝ))⁻¹)*A t))) := by rw [hVV]
          _ = _ := by ring
    _ = _ := by
        rw [ENNReal.inv_mul_cancel hD hD',mul_one,← ENNReal.ofReal_inv_of_pos (pow_pos hv _),← ENNReal.ofReal_mul (pow_nonneg hC₀ _),← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hC₀ _) (mul_nonneg hG (inv_nonneg.mpr (zero_le_one.trans (one_le_harmonic hn)))))]
        congr 1
        rw [div_pow]
        ring

end NonparametricBayes.ClusterOdds
end
