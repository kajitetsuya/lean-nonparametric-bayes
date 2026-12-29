/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.DirichletLimit.OuterOscillation

/-! # Small oscillation of sums with independent weights
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Lemma 10. The bound holds for every number of terms, and the weights need not have mean zero. The supremum over the class is not assumed measurable, and the outer mean is taken jointly over the points and the weights.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Real Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace NonparametricBayes.OuterTest

/-- A selection of different coordinates of a product measure is a product measure. -/
theorem measurePreserving_select {I J : Type*} [Fintype I] [Fintype J] {X : J → Type*} [∀ j, MeasurableSpace (X j)] (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)] {e : I → J} (he : Function.Injective e) :
    MeasurePreserving (fun x : ∀ j, X j => fun i => x (e i)) (Measure.pi μ) (Measure.pi fun i => μ (e i)) := by
  classical
  have hm : Measurable (fun x : ∀ j, X j => fun i => x (e i)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : ∀ j, Set (X j) := fun j => {y | ∀ i (h : e i = j), h ▸ y ∈ s i}
  have h₁ (i : I) : t (e i) = s i := by
    ext y
    constructor
    · exact fun h => h i rfl
    · intro h i' h'
      obtain rfl := he h'
      exact h
  have h₂ (j : J) (hj : j ∉ Finset.univ.image e) : t j = univ := by
    ext y
    refine ⟨fun _ => mem_univ _,fun _ i h => absurd (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩) hj⟩
  have h₃ : (fun x : ∀ j, X j => fun i => x (e i)) ⁻¹' univ.pi s = univ.pi t := by
    ext x
    simp only [mem_preimage,mem_univ_pi]
    constructor
    · intro h j i hi
      subst hi
      exact h i
    · intro h i
      rw [← h₁]
      exact h _
  rw [h₃,Measure.pi_pi,← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e)) fun j _ hj => by rw [h₂ j hj,measure_univ],Finset.prod_image fun _ _ _ _ h => he h]
  exact Finset.prod_congr rfl fun i _ => by rw [h₁]

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] {R : Measure ℝ} [IsProbabilityMeasure R] {F : Set (X → ℝ)} {G : X → ℝ}

/-- The mean of the largest weight is small against the square root of the number of weights. -/
theorem exists_maximum (hL : lorentzNorm R 2 ≠ ⊤) {ε : ℝ≥0∞} (he : 0 < ε) : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
    ∀ K : ℕ, ∫⁻ w : Fin K → ℝ, ⨆ i, ‖w i‖ₑ ∂Measure.pi (fun _ : Fin K => R) ≤
      B+ENNReal.ofReal √K*ε := by
  have h₁ := (tendsto_lintegral_iSup_enorm_div_sqrt R hL).eventually (ge_mem_nhds he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h₁
  let m (K : ℕ) := ∫⁻ w : Fin K → ℝ, ⨆ i, ‖w i‖ₑ ∂Measure.pi (fun _ : Fin K => R)
  have hi : Integrable (fun t : ℝ => t) R := (memLp_id_two_of_lorentzNorm_ne_top R hL).integrable one_le_two
  have hm (K : ℕ) : m K ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑ i : Fin K, ∫⁻ w : Fin K → ℝ, ‖w i‖ₑ ∂Measure.pi (fun _ : Fin K => R)) (ENNReal.sum_ne_top.mpr fun i _ => ?_) ?_
    · exact ((measurePreserving_eval (fun _ : Fin K => R) i).integrable_comp aestronglyMeasurable_id).mpr hi |>.2.ne
    · rw [← lintegral_finsetSum _ fun i _ => (measurable_pi_apply i).eNorm]
      exact lintegral_mono fun w => iSup_le fun i => Finset.single_le_sum (f := fun i => ‖w i‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ i)
  refine ⟨∑ j ∈ Finset.range (N+1), m j,ENNReal.sum_ne_top.mpr fun j _ => hm j,fun K => ?_⟩
  by_cases hK : K < N+1
  · exact (Finset.single_le_sum (f := m) (fun _ _ => zero_le) (Finset.mem_range.mpr hK)).trans le_self_add
  · have h₂ := hN K (by omega)
    have h₃ : ENNReal.ofReal √(K : ℝ) ≠ 0 := by
      have : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      positivity
    exact le_add_left ((ENNReal.inv_mul_le_iff h₃ ENNReal.ofReal_ne_top).mp h₂)

/-- The outer mean of the weighted sums over a small part of the class, for every number of terms. -/
theorem exists_weighted (hd : IsDonskerL2 P F) (hm : AEMeasurable G P) (hG : MemLp G 2 P)
    (hg : ∀ f ∈ F, ∀ z, |f z| ≤ G z) (hL : lorentzNorm R 2 ≠ ⊤) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ K : ℕ, outerLIntegral ((Measure.pi fun _ : Fin K => P).prod (Measure.pi fun _ : Fin K => R))
      (fun z => ⨆ h ∈ centeredPairs P F δ, ‖∑ i, z.2 i*h (z.1 i)‖ₑ) ≤ B+ENNReal.ofReal √K*ENNReal.ofReal ε := by
  let l := (lorentzNorm R 2).toReal
  have hl : 0 ≤ l := ENNReal.toReal_nonneg
  obtain ⟨δ,hδ,h⟩ :=
      exists_eventually_outerLIntegral_pi_le hd hm hG hg (show 0 < ε/(4*(l+1)) by positivity)
  obtain ⟨C,hC,hb⟩ :=
      exists_blockMean_le_envelopePrice P (evals (centeredPairs P F δ)) (aemeasurable_budget P hm)
        ((memLp_budget hG).integrable one_le_two)
    (fun h => centeredPairs_le hG hg h h.2) h
  obtain ⟨B,hB,hB'⟩ :=
      exists_maximum hL
        (show 0 <
          ENNReal.ofReal (ε/2)/(2*(C+1)) from ENNReal.div_pos (by positivity)
            (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hC,by norm_num⟩)))
  refine ⟨δ,hδ,2*C*B,ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC) hB,fun K => ?_⟩
  have h₁ :=
      outerLIntegral_prod_pi_le P (evals (centeredPairs P F δ)) hb (Measure.pi fun _ : Fin K => R)
  simp only [iSup_subtype,evals] at h₁
  refine h₁.trans ?_
  let e := ENNReal.ofReal (ε/2)/(2*(C+1))
  let q := ENNReal.ofReal √(K : ℝ)
  have h₂ : 2*C*e ≤ ENNReal.ofReal (ε/2) := by
    refine (mul_le_mul_left (mul_le_mul_right (le_self_add : C ≤ C+1) 2) e).trans ?_
    exact ENNReal.mul_div_le
  have h₃ : 2*lorentzNorm R 2*ENNReal.ofReal (ε/(4*(l+1))) ≤ ENNReal.ofReal (ε/2) := by
    rw [← ENNReal.ofReal_toReal hL,show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change 2*l*(ε/(4*(l+1))) ≤ ε/2
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc
    2*(C*(∫⁻ w, ⨆ i, ‖w i‖ₑ ∂Measure.pi fun _ : Fin K => R)+(∫⁻ w, layerWeight w ∂Measure.pi fun _ : Fin K => R)*ENNReal.ofReal (ε/(4*(l+1)))) ≤ 2*(C*(B+q*e)+(q*lorentzNorm R 2)*ENNReal.ofReal (ε/(4*(l+1)))) :=
      mul_le_mul_right (add_le_add (mul_le_mul_right (hB' K) _) (mul_le_mul_left (lintegral_layerWeight_le R K) _)) _
    _ = 2*C*B+q*(2*C*e+2*lorentzNorm R 2*ENNReal.ofReal (ε/(4*(l+1)))) := by ring
    _ ≤ 2*C*B+q*(ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2)) := add_le_add le_rfl (mul_le_mul_right (add_le_add h₂ h₃) _)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

end NonparametricBayes.OuterTest
end
