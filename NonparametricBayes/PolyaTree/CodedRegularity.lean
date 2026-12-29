/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CastilloShapes
public import NonparametricBayes.Mixture.CauchyObstruction

/-! # Hölder oscillation and balance of coded probabilities
Castillo (2017), Theorem 1, p. 2078. The proof uses only a
uniform coding and control of the density oscillation on cells.
The observation space need not carry an order or a metric.
-/
@[expose] public section
open MeasureTheory Set Real
open scoped ENNReal
namespace NonparametricBayes
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {code : X → ℕ → Bool}

omit [IsProbabilityMeasure μ] in
theorem measureReal_preimage_binaryCell_eq_one (hc : Measurable code)
    (hu : μ.map code = uniformPaths Bool)
    (l : List Bool) : μ.real (code ⁻¹' binaryCell l)*2^l.length = 1 := by
  obtain ⟨x,hx⟩ := binaryCell_nonempty l
  have he := uniformPaths_cell_eq_one (A := Bool) l.length x
  rw [← binaryCell_eq_pathCell,show pathNode x l.length = l from hx,← hu,
    Measure.map_apply hc (measurableSet_binaryCell l)] at he
  have ht := congrArg ENNReal.toReal he
  rw [mul_comm,measureReal_def]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,show (2:ℝ≥0∞).toReal = 2 by norm_num,
    ENNReal.toReal_one,Fintype.card_bool,Nat.cast_ofNat] using ht

theorem IsUnitDensity.binaryMass_mem_Icc (h : IsUnitDensity μ f)
    (hc : Measurable code) (hu : μ.map code = uniformPaths Bool) (l : List Bool)
    {a b : ℝ} (hf : ∀ x ∈ code ⁻¹' binaryCell l, f x ∈ Icc a b) :
    binaryMass ((profileLaw μ f).map code) l*2^l.length ∈ Icc a b := by
  let S := code ⁻¹' binaryCell l
  have hs : MeasurableSet S := hc (measurableSet_binaryCell l)
  have he : binaryMass ((profileLaw μ f).map code) l = ∫ x in S, f x ∂μ := by
    rw [binaryMass,measureReal_def,Measure.map_apply hc (measurableSet_binaryCell l)]
    exact h.measureReal_profileLaw_eq_integral_restrict hs
  have hm (c : ℝ) : (∫ _x in S, c ∂μ)*2^l.length = c := by
    rw [setIntegral_const,smul_eq_mul,mul_right_comm,measureReal_preimage_binaryCell_eq_one hc hu l,
        one_mul]
  rw [he]
  exact ⟨(hm a).symm.trans_le (mul_le_mul_of_nonneg_right
    (setIntegral_mono_on (integrable_const _).integrableOn h.2.2.1.integrableOn
      hs (fun x hx => (hf x hx).1)) (by positivity)),
    (mul_le_mul_of_nonneg_right (setIntegral_mono_on h.2.2.1.integrableOn
      (integrable_const _).integrableOn hs (fun x hx => (hf x hx).2)) (by positivity)).trans_eq (hm b)⟩

theorem IsUnitDensity.regularPathTruth_map_profileLaw (h : IsUnitDensity μ f) (hc : Measurable code)
    (hu : μ.map code = uniformPaths Bool) {c C H α : ℝ} (h₀ : 0 < c)
    (hf : ∀ x, f x ∈ Icc c C)
    (ho : ∀ l, ∀ x ∈ code ⁻¹' binaryCell l, ∀ y ∈ code ⁻¹' binaryCell l,
      |f y-f x| ≤ H*((2:ℝ)^(-α))^l.length) :
    RegularPathTruth ((profileLaw μ f).map code) α c (max C (H/c)) := by
  let P := (profileLaw μ f).map code
  have hi := h.isProbabilityMeasure_profileLaw
  have hp : IsProbabilityMeasure P := ⟨by
    unfold P
    rw [Measure.map_apply hc MeasurableSet.univ,preimage_univ,measure_univ]⟩
  intro l
  obtain ⟨hl,hr⟩ := h.binaryMass_mem_Icc hc hu l (fun x _ => hf x)
  refine ⟨⟨hl,hr.trans (le_max_left _ _)⟩,?_⟩
  obtain ⟨x,hx⟩ : (code ⁻¹' binaryCell l).Nonempty := by
    by_contra! he
    have hu' := measureReal_preimage_binaryCell_eq_one hc hu l
    rw [he,measureReal_empty,zero_mul] at hu'
    exact zero_ne_one hu'
  let e := H*((2:ℝ)^(-α))^l.length
  have ho' (y) (hy : y ∈ code ⁻¹' binaryCell l) : f y ∈ Icc (f x-e) (f x+e) := by
    have ht : |f y-f x| ≤ e := ho l x hx y hy
    exact ⟨by linarith [abs_le.mp ht],by linarith [abs_le.mp ht]⟩
  have ha := h.binaryMass_mem_Icc hc hu l ho'
  have hh' := h.binaryMass_mem_Icc hc hu (false::l) (fun y hy => ho' y (by
    rw [binaryCell_cons] at hy;exact hy.1))
  let M := binaryMass P l*2^l.length
  have hM : c ≤ M := hl
  have hem : |2*M*(binaryTransition P l-1/2)| ≤ 2*e := by
    change binaryMass P (false::l)*2^(l.length+1) ∈ Icc (f x-e) (f x+e) at hh'
    change M ∈ Icc (f x-e) (f x+e) at ha
    rw [((binaryFlow_binaryMass P).2 l).2.2.1,pow_succ] at hh'
    unfold M at *
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2,hh'.1,hh'.2]
  have hm := h₀.trans_le hM
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*M)] at hem
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C (H/c)) (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ h₀]
  change |binaryTransition P l-1/2| *c ≤ e
  linarith [mul_le_mul_of_nonneg_left hM (abs_nonneg (binaryTransition P l-1/2))]

end NonparametricBayes
