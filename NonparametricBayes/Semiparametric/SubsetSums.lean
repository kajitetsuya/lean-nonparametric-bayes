/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.SignCube
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration

/-! # Signed sums of a small empirical process
This result replaces a step in the proof of Theorem 1 of Ray and van der Vaart, Annals of Statistics 48 (2020), pp. 14–16 of the PDF. The argument here is different. If the centered sums of a class are uniformly small with high probability and the variances are small, the sums over any subset of the sample are uniformly small with high probability. The class need not be countable. All exceptional sets are measurable.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes.SignCube

variable {Z T : Type*} [MeasurableSpace Z] {F : Measure Z} [IsProbabilityMeasure F] {n : ℕ} {g : T → Z → ℝ} {K : ℝ}

/-- The sample that takes the coordinates in `S` from the first sample and the others from the second. -/
def splice (S : Finset (Fin n)) (p : (Fin n → Z) × (Fin n → Z)) : Fin n → Z := fun i => if i ∈ S then p.1 i else p.2 i

theorem measurePreserving_splice (S : Finset (Fin n)) :
    MeasurePreserving (splice (Z := Z) S) ((Measure.pi fun _ => F).prod (Measure.pi fun _ => F)) (Measure.pi fun _ => F) := by
  have h₁ := (measurePreserving_arrowProdEquivProdArrow Z Z (Fin n) (fun _ => F) fun _ => F).symm
  have h₂ : ∀ i : Fin n, MeasurePreserving (fun p : Z × Z => if i ∈ S then p.1 else p.2) (F.prod F) F := fun i => by
    by_cases h : i ∈ S
    · simpa only [h,ite_true] using measurePreserving_fst
    · simpa only [h,ite_false] using measurePreserving_snd
  exact (measurePreserving_pi _ _ h₂).comp h₁

/-- One centered sum over part of the sample is small with probability at least three quarters. -/
theorem part_le {f : Z → ℝ} (hf : MemLp f 2 F) (h₀ : ∫ z, f z ∂F = 0) (hK : 0 < K)
    (hv : n*∫ z, f z^2 ∂F ≤ K^2/4) (S : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n => F) {y | K ≤ |∑ i, if i ∈ S then 0 else f (y i)|} ≤ ENNReal.ofReal (1/4) := by
  let X : Fin n → Z → ℝ := fun i => if i ∈ S then 0 else f
  have hX (i : Fin n) : MemLp (X i) 2 F := by
    by_cases h : i ∈ S
    · simp [X,h]
    · simpa only [X,h,ite_false] using hf
  have hX₀ (i : Fin n) : ∫ z, X i z ∂F = 0 := by
    by_cases h : i ∈ S
    · simp [X,h]
    · simpa only [X,h,ite_false] using h₀
  have h₁ : (fun y : Fin n → Z => ∑ i, if i ∈ S then 0 else f (y i)) = ∑ i, fun y : Fin n → Z => X i (y i) := by
    funext y
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ S <;> simp [X,h]
  have h₂ (i : Fin n) : MemLp (fun y : Fin n → Z => X i (y i)) 2 (Measure.pi fun _ => F) :=
    (hX i).comp_measurePreserving (measurePreserving_eval _ i)
  have h₃ : MemLp (∑ i, fun y : Fin n → Z => X i (y i)) 2 (Measure.pi fun _ => F) := memLp_finsetSum' _ fun i _ => h₂ i
  have h₄ : (∫ y, (∑ i, fun y : Fin n → Z => X i (y i)) y ∂Measure.pi fun _ : Fin n => F) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (h₂ i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := integral_comp_eval (μ := fun _ : Fin n => F) (i := i) (hX i).aestronglyMeasurable
    exact h.trans (hX₀ i)
  have h₅ : variance (∑ i, fun y : Fin n → Z => X i (y i)) (Measure.pi fun _ => F) ≤ K^2/4 := by
    rw [variance_sum_pi hX]
    refine le_trans (Finset.sum_le_card_nsmul _ _ (∫ z, f z^2 ∂F) fun i _ => ?_) (by simpa using hv)
    rw [variance_of_integral_eq_zero (hX i).aestronglyMeasurable.aemeasurable (hX₀ i)]
    by_cases h : i ∈ S
    · simpa [X,h] using integral_nonneg fun z => sq_nonneg (f z)
    · simp [X,h]
  have h₆ := meas_ge_le_variance_div_sq h₃ hK
  rw [h₄] at h₆
  simp only [sub_zero] at h₆
  have h₇ : {y : Fin n → Z | K ≤ |∑ i, if i ∈ S then 0 else f (y i)|} = {y | K ≤ |(∑ i, fun y : Fin n → Z => X i (y i)) y|} :=
    Set.ext fun y => by rw [mem_ofPred_eq,mem_ofPred_eq,← congrFun h₁ y]
  rw [h₇]
  refine h₆.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The sums over a subset are uniformly small outside a measurable set. -/
theorem exists_sums (hg : ∀ t, MemLp (g t) 2 F) (h₀ : ∀ t, ∫ z, g t z ∂F = 0) (hK : 0 < K)
    (hv : ∀ t, n*∫ z, g t z^2 ∂F ≤ K^2/4)
    {G : Set (Fin n → Z)} (hG : MeasurableSet G) (hs : ∀ x ∈ G, ∀ t, |∑ i, g t (x i)| ≤ K) (S : Finset (Fin n)) :
    ∃ B, MeasurableSet B ∧ (Measure.pi fun _ => F) B ≤ 2*(Measure.pi fun _ => F) Gᶜ ∧ ∀ x ∉ B, ∀ t, |∑ i ∈ S, g t (x i)| ≤ 2*K := by
  let μ := Measure.pi fun _ : Fin n => F
  let q : (Fin n → Z) → ℝ≥0∞ := fun x => μ (Prod.mk x ⁻¹' (splice S ⁻¹' Gᶜ))
  have hq : Measurable q :=
      measurable_measure_prodMk_left ((measurePreserving_splice (F := F) S).measurable hG.compl)
  have hq₁ : ∫⁻ x, q x ∂μ = μ Gᶜ := by
    rw [← (measurePreserving_splice (F := F) S).measure_preimage hG.compl.nullMeasurableSet,
      Measure.prod_apply ((measurePreserving_splice (F := F) S).measurable hG.compl)]
  refine ⟨{x | 2⁻¹ ≤ q x},measurableSet_le measurable_const hq,?_,fun x hx t => ?_⟩
  · have h := meas_ge_le_lintegral_div (μ := μ) hq.aemeasurable (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.mpr two_ne_zero)
    rw [hq₁,div_eq_mul_inv,inv_inv,mul_comm] at h
    exact h
  have h₁ : q x < 2⁻¹ := not_le.mp hx
  have h₂ := part_le (hg t) (h₀ t) hK (hv t) S
  have h₃ : μ (Prod.mk x ⁻¹' (splice S ⁻¹' Gᶜ) ∪ {y | K ≤ |∑ i, if i ∈ S then 0 else g t (y i)|}) < 1 := by
    refine (measure_union_le _ _).trans_lt ?_
    have h₄ : ENNReal.ofReal (1/4) ≤ 2⁻¹ := by
      rw [show (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact (ENNReal.add_lt_add_of_lt_of_le ((h₂.trans h₄).trans_lt (by simp)).ne h₁ (h₂.trans h₄)).trans_eq ENNReal.inv_two_add_inv_two
  obtain ⟨y,hy⟩ : ∃ y, y ∉ Prod.mk x ⁻¹' (splice S ⁻¹' Gᶜ) ∪ {y | K ≤ |∑ i, if i ∈ S then 0 else g t (y i)|} := by
    by_contra h
    push Not at h
    rw [eq_univ_of_forall h,measure_univ] at h₃
    exact lt_irrefl _ h₃
  rw [mem_union,not_or] at hy
  have h₅ : splice S (x,y) ∈ G := not_not.mp hy.1
  have h₆ : |∑ i, if i ∈ S then 0 else g t (y i)| < K := not_le.mp hy.2
  have h₇ : ∑ i, g t (splice S (x,y) i) = (∑ i ∈ S, g t (x i))+∑ i, if i ∈ S then 0 else g t (y i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have h₈ : ∑ i, (if i ∈ S then 0 else g t (y i)) = ∑ i ∈ Finset.univ.filter (· ∉ S), g t (y i) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [h]
    rw [h₈]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i hi => ?_)
    · rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
      exact Finset.sum_congr rfl fun i hi => by simp [splice,hi]
    · simp [splice,(Finset.mem_filter.mp hi).2]
  have h₈ := hs _ h₅ t
  rw [h₇] at h₈
  rw [abs_le] at *
  rw [abs_lt] at h₆
  constructor <;> linarith

end NonparametricBayes.SignCube
