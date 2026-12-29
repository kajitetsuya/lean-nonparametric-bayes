/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.SpeciesSampling.DirichletAverageLimit
import NonparametricBayes.Dirichlet.GammaSum
import EmpiricalProcess.Weak.ProhorovConversePolish
import EmpiricalProcess.Weak.BoundedFunctions

/-! # Processes of averages with Dirichlet weights
Used for GV (2017), Lemma 14.39, p. 471, and Franssen and van der Vaart (2022), Theorem 1. Under the moment conditions below, and for a totally bounded index set, the scaled averages converge weakly to a tight Gaussian process if the scaled sums are asymptotically equicontinuous. This condition is empty for finitely many functions. No measurability of the process is assumed.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace NonparametricBayes.DirichletAverages
open GammaMoments EmpiricalProcess.CubeRoot

variable {T Θ : Type*} [MeasurableSpace Θ] {m : ℕ → ℕ} {a : ∀ n, Fin (m n) → ℝ≥0} {ρ : ∀ n, Fin (m n) → Measure Θ} {φ : Θ → T → ℝ} {H : Θ → ℝ} {B : ℝ} {V : T → T → ℝ} {μ : T → ℝ} [∀ n i, IsProbabilityMeasure (ρ n i)]

instance (n : ℕ) : IsProbabilityMeasure (rowLaw a ρ n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

/-- The total weight has a gamma law. -/
theorem map_sum_eq_gammaCell (a : ∀ n, Fin (m n) → ℝ≥0) (ρ : ∀ n, Fin (m n) → Measure Θ)
    [∀ n i, IsProbabilityMeasure (ρ n i)] (n : ℕ) : (rowLaw a ρ n).map (fun x => ∑ i, (x i).1) =
      gammaCell (∑ i, a n i) := by
  have h₁ : (rowLaw a ρ n).map (fun x i => (x i).1) = Measure.pi fun i => gammaCell (a n i) :=
    (measurePreserving_pi (fun i => (gammaCell (a n i)).prod (ρ n i)) (fun i => gammaCell (a n i)) fun i => measurePreserving_fst).map_eq
  have h₂ : Measurable fun x : Fin (m n) → ℝ × Θ => fun i => (x i).1 := Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  rw [← NonparametricBayes.map_sum_eq_gammaCell,← h₁,Measure.map_map (by fun_prop) h₂]
  rfl

/-- The mean squared distance of a gamma variable to its mean. -/
theorem integral_gammaCell_eq (b : ℝ≥0) : ∫ x, (x-b)^2 ∂gammaCell b = b := by
  have h₁ : Integrable (fun x : ℝ => x) (gammaCell b) := (gamma_memLp b).integrable one_le_two
  have h₂ (x : ℝ) : (x-b)^2 = x^2-2*(b : ℝ)*x+(b : ℝ)^2 := by ring
  simp only [h₂]
  have h₃ : Integrable (fun x : ℝ => x^2-2*(b : ℝ)*x) (gammaCell b) := (gammaCell_pow_integrable b 2).sub (h₁.const_mul _)
  rw [integral_add h₃ (integrable_const _),
      integral_sub (gammaCell_pow_integrable b 2)
        (h₁.const_mul
          _),integral_const_mul,integral_gammaCell_eq_one_add,NonparametricBayes.integral_gammaCell_eq]
  simp
  ring

/-- The scaled total weight has limit one in probability. -/
theorem Conditions.tendsto_measure_rowLaw_setOf_le (h : Conditions a ρ φ H B V μ) {δ : ℝ}
    (hδ : 0 < δ) :
      Tendsto (fun n => rowLaw a ρ n {x | δ ≤ abs ((∑ i, (x i).1)/(n : ℝ)-1)}) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => ENNReal.ofReal ((∑ i, (a n i : ℝ))/n*(4/δ^2)*(n : ℝ)⁻¹)) atTop (𝓝 0) := by
    have h₂ := ((h.total.mul_const (4/δ^2)).mul tendsto_inv_atTop_nhds_zero_nat)
    rw [mul_zero] at h₂
    simpa using ENNReal.tendsto_ofReal h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ (Eventually.of_forall fun _ => zero_le) ?_
  have h₂ : ∀ᶠ n : ℕ in atTop, abs ((∑ i, (a n i : ℝ))/n-1) < δ/2 := by
    have h₃ := Metric.tendsto_nhds.mp h.total (δ/2) (half_pos hδ)
    simpa only [Real.dist_eq] using h₃
  filter_upwards [h₂,eventually_gt_atTop 0] with n h₃ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let b : ℝ≥0 := ∑ i, a n i
  have hb : (b : ℝ) = ∑ i, (a n i : ℝ) := NNReal.coe_sum _ _
  have hm : Measurable fun x : Fin (m n) → ℝ × Θ => ∑ i, (x i).1 := Finset.measurable_fun_sum _ fun i _ => measurable_fst.comp (measurable_pi_apply i)
  have h₄ : rowLaw a ρ n {x | δ ≤ abs ((∑ i, (x i).1)/(n : ℝ)-1)} ≤ gammaCell b {y | (δ*n/2)^2 ≤ (y-b)^2} := by
    have hs : MeasurableSet {y : ℝ | (δ*n/2)^2 ≤ (y-b)^2} := measurableSet_le measurable_const (by fun_prop)
    rw [← map_sum_eq_gammaCell a ρ n,Measure.map_apply hm hs]
    refine measure_mono fun x hx => ?_
    have hx' : δ ≤ abs ((∑ i, (x i).1)/(n : ℝ)-1) := hx
    change (δ*n/2)^2 ≤ (∑ i, (x i).1-b)^2
    rw [← hb] at h₃
    have h₅ : δ/2 ≤ abs ((∑ i, (x i).1)/(n : ℝ)-b/n) := by
      have := abs_sub_le ((∑ i, (x i).1)/(n : ℝ)) (b/n) 1
      linarith
    rw [← sub_div,abs_div,abs_of_pos hn',le_div_iff₀ hn'] at h₅
    rw [← sq_abs (∑ i, (x i).1-(b : ℝ))]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith
  refine h₄.trans ?_
  have hi : Integrable (fun x : ℝ => (x-b)^2) (gammaCell b) := ((gamma_memLp b).sub (memLp_const (b : ℝ))).integrable_sq
  have h₅ := mul_meas_ge_le_integral_of_nonneg (μ := gammaCell b) (f := fun x : ℝ => (x-b)^2) (Eventually.of_forall fun x => sq_nonneg _) hi ((δ*n/2)^2)
  rw [integral_gammaCell_eq] at h₅
  have h₆ : 0 < (δ*n/2)^2 := by positivity
  rw [← ENNReal.ofReal_toReal (measure_ne_top (gammaCell b) {y | (δ*n/2)^2 ≤ (y-b)^2})]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₇ : (gammaCell b).real {y | (δ*n/2)^2 ≤ (y-b)^2} ≤ b/(δ*n/2)^2 := by
    rw [le_div_iff₀ h₆]
    linarith
  refine h₇.trans_eq ?_
  rw [hb]
  field_simp
  norm_num

theorem Conditions.tendsto_measure_rowLaw_setOf_lt (h : Conditions a ρ φ H B V μ) {ε : ℝ}
    (hε : 0 < ε) :
      Tendsto (fun n => rowLaw a ρ n {x | ε < abs ((n : ℝ)/(∑ i, (x i).1)-1)}) atTop (𝓝 0) := by
  let δ := min (1/2) (ε/2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h.tendsto_measure_rowLaw_setOf_le hδ) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine measure_mono fun x hx => ?_
  by_contra hc
  have h₁ : abs ((∑ i, (x i).1)/(n : ℝ)-1) < δ := not_le.mp hc
  have h₂ : ε < abs ((n : ℝ)/(∑ i, (x i).1)-1) := hx
  let q := (∑ i, (x i).1)/(n : ℝ)
  have h₃ : (n : ℝ)/(∑ i, (x i).1) = q⁻¹ := (inv_div _ _).symm
  have h₄ : 1/2 < q := by
    have := (abs_lt.mp h₁).1
    have h₅ : δ ≤ 1/2 := min_le_left _ _
    change -δ < q-1 at this
    linarith
  have h₆ : q⁻¹-1 = -(q-1)*q⁻¹ := by
    have : q ≠ 0 := by linarith
    field_simp
    ring
  rw [h₃,h₆,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr (by linarith : 0 < q))] at h₂
  have h₇ : q⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h₈ : abs (q-1)*q⁻¹ ≤ δ*2 := mul_le_mul h₁.le h₇ (inv_nonneg.mpr (by linarith)) hδ.le
  have h₉ : δ ≤ ε/2 := min_le_right _ _
  linarith

/-- The total weight is positive almost surely if the sum of the parameters is positive. -/
theorem total_positive {n : ℕ} (h : 0 < ∑ i, (a n i : ℝ)) : ∀ᵐ x ∂rowLaw a ρ n, 0 < ∑ i, (x i).1 := by
  have hm : Measurable fun x : Fin (m n) → ℝ × Θ => ∑ i, (x i).1 := Finset.measurable_fun_sum _ fun i _ => measurable_fst.comp (measurable_pi_apply i)
  have h₁ : 0 < ∑ i, a n i := by exact_mod_cast h
  have h₂ := (gammaCell_support (∑ i, a n i)).mono fun _ hx => hx.2.mpr h₁
  rw [← map_sum_eq_gammaCell a ρ n] at h₂
  exact ae_of_ae_map hm.aemeasurable h₂

theorem Conditions.average_eq (h : Conditions a ρ φ H B V μ) {n : ℕ} (hn : 0 < n) {x : Fin (m n) → ℝ × Θ} (hx : ∑ i, (x i).1 ≠ 0) :
    toLInf (scaledAverage a ρ φ n x) = ((n : ℝ)/∑ i, (x i).1) • toLInf (scaledSum a ρ φ n x) := by
  have h₁ (t : T) : scaledAverage a ρ φ n x t = ((n : ℝ)/∑ i, (x i).1)*scaledSum a ρ φ n x t :=
      average_identity_eq hn x (fun θ => φ θ t) _ hx
  have h₂ := h.bddAbove_range_norm_scaledSum n x
  have h₃ : BddAbove (range fun t => ‖scaledAverage a ρ φ n x t‖) := by
    obtain ⟨C,hC⟩ := h₂
    refine ⟨‖(n : ℝ)/∑ i, (x i).1‖*C,?_⟩
    rintro _ ⟨t,rfl⟩
    change ‖scaledAverage a ρ φ n x t‖ ≤ _
    rw [h₁,norm_mul]
    exact mul_le_mul_of_nonneg_left (hC ⟨t,rfl⟩) (norm_nonneg _)
  ext t
  rw [toLInf_apply h₃,h₁]
  change _ = ((n : ℝ)/∑ i, (x i).1)*toLInf (scaledSum a ρ φ n x) t
  rw [toLInf_apply h₂]

/-- The scaled averages converge as processes if the scaled sums are asymptotically equicontinuous. -/
theorem Conditions.exists_process [Nonempty T] [PseudoMetricSpace T] (h : Conditions a ρ φ H B V μ)
    (hT : TotallyBounded (univ : Set T))
    (he : AsymptoticallyEquicontinuous (fun n => rowLaw a ρ n) (fun n x => toLInf (scaledSum a ρ φ n x)) atTop) :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => V (c j) (c l)-μ (c j)*μ (c l))) ∧
      WeakConv (fun n => rowLaw a ρ n) (fun n x => toLInf (scaledAverage a ρ φ n x)) atTop W := by
  have hm := h.weakConv_rowLaw
  have h₁ (t : T) : AsymptoticallyTight (fun n => rowLaw a ρ n) (fun n x => toLInf (scaledSum a ρ φ n x) t) atTop := by
    have h₂ := (hm 1 fun _ => t).map (g := fun v : EuclideanSpace ℝ (Fin 1) => v 0) (PiLp.continuous_apply 2 _ 0)
    have hc : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0 := PiLp.continuous_apply 2 _ 0
    have : IsProbabilityMeasure ((multivariateGaussian 0 (Matrix.of fun j l : Fin 1 => V t t-μ t*μ t)).map fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
      (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
    exact h₂.asymptoticallyTight_of_polishSpace
  obtain ⟨W,hW,hK,hc,hg⟩ := exists_weakConv_of_asymptoticallyTight (fun k c => multivariateGaussian 0 (Matrix.of fun j l => V (c j) (c l)-μ (c j)*μ (c l))) (asymptoticallyTight_of_equicontinuous hT h₁ he) hm
  refine ⟨W,hW,hK,fun k c => map_coordVec_eq (hg k c),?_⟩
  refine (WeakTools.weakConv_scale hc fun ε hε => h.tendsto_measure_rowLaw_setOf_lt
      hε).of_distTendstoOuterProb fun ε hε => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0,h.total.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))] with n hn h₂
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at h₂
  symm
  refine measure_mono_null (fun x hx => ?_) (ae_iff.mp (total_positive (ρ := ρ) (show 0 < ∑ i, (a n i : ℝ) by linarith)))
  intro h₃
  have h₄ : ε < dist (((n : ℝ)/∑ i, (x i).1) • toLInf (scaledSum a ρ φ n x)) (toLInf (scaledAverage a ρ φ n x)) := hx
  rw [h.average_eq hn h₃.ne',dist_self] at h₄
  exact h₄.not_gt hε

/-- The scaled averages of finitely many functions converge in distribution. -/
theorem Conditions.exists_finite_limit [Nonempty T] [Finite T] (h : Conditions a ρ φ H B V μ) :
    ∃ W : Measure (LInf T), IsProbabilityMeasure W ∧ (∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf T), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ W K) ∧
      (∀ k (c : Fin k → T), W.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun j l => V (c j) (c l)-μ (c j)*μ (c l))) ∧
      WeakConv (fun n => rowLaw a ρ n) (fun n x => toLInf (scaledAverage a ρ φ n x)) atTop W := by
  let e (t : T) : ℝ := ((Finite.equivFin T t : ℕ) : ℝ)
  let := PseudoMetricSpace.induced e inferInstance
  refine h.exists_process finite_univ.totallyBounded fun ε η hε hη => ⟨1,one_pos,?_⟩
  have h₁ (n : ℕ) : {x : Fin (m n) → ℝ × Θ | ∃ s t, dist s t < 1 ∧ ε < abs (toLInf (scaledSum a ρ φ n x) s-toLInf (scaledSum a ρ φ n x) t)} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨s,t,h₂,h₃⟩ := hx
    have h₄ : Finite.equivFin T s = Finite.equivFin T t := by
      have h₅ : dist (e s) (e t) < 1 := h₂
      rw [Real.dist_eq] at h₅
      have h₆ := abs_lt.mp h₅
      refine Fin.ext (Nat.le_antisymm ?_ ?_)
      · have : ((Finite.equivFin T s : ℕ) : ℝ) < ((Finite.equivFin T t+1 : ℕ) : ℝ) := by push_cast; change e s < e t+1; linarith [h₆.2]
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
      · have : ((Finite.equivFin T t : ℕ) : ℝ) < ((Finite.equivFin T s+1 : ℕ) : ℝ) := by push_cast; change e t < e s+1; linarith [h₆.1]
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    rw [(Finite.equivFin T).injective h₄,sub_self,abs_zero] at h₃
    exact h₃.not_gt hε
  simp only [h₁,measure_empty,limsup_const]
  exact ENNReal.ofReal_pos.mpr hη

end NonparametricBayes.DirichletAverages
end
