/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LaplaceExt

/-! # Tightness and the continuity theorem
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 2.2, PDF p. 8. Filters need no countability restriction. Pointwise convergence at each fixed real argument suffices.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

def envelope (P : ProbabilityMeasure ℝ) := laplace P 1 + laplace P (-1)

theorem measure_compl_Icc_le_envelope (P : ProbabilityMeasure ℝ) (r : ℝ) :
    (P : Measure ℝ) (Icc (-r) r)ᶜ ≤ envelope P / ENNReal.ofReal (exp r) := by
  have he : (∫⁻ x, expo 1 x + expo (-1) x ∂(P : Measure ℝ)) = envelope P := by
    rw [lintegral_add_left (expo_measurable 1)]
    rfl
  rw [← he]
  refine le_trans (measure_mono ?_) (meas_ge_le_lintegral_div
    ((expo_measurable 1).add (expo_measurable (-1))).aemeasurable
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne' ENNReal.ofReal_ne_top)
  intro x hx
  change ENNReal.ofReal (exp r) ≤ expo 1 x + expo (-1) x
  rw [mem_compl_iff,mem_Icc,not_and_or] at hx
  rcases hx with h|h
  · exact le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (show r ≤ -1*x by linarith))) le_add_self
  exact le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (show r ≤ 1*x by linarith))) le_self_add

theorem laplace_compact {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    IsCompact (closure {P : ProbabilityMeasure ℝ | envelope P ≤ C}) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have ht := ENNReal.tendsto_ofReal_atTop.comp tendsto_exp_atTop
  have hh := ENNReal.Tendsto.const_mul ht.inv (Or.inr hC)
  rw [ENNReal.inv_top,mul_zero] at hh
  obtain ⟨r,hr⟩ := (hh.eventually (gt_mem_nhds hε)).exists
  refine ⟨Icc (-r) r,isCompact_Icc,?_⟩
  rintro _ ⟨P,hP,rfl⟩
  refine (measure_compl_Icc_le_envelope P r).trans ?_
  rw [div_eq_mul_inv]
  exact (mul_le_mul' hP le_rfl).trans hr.le

variable {A : Type*} {l : Filter A} {P : A → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}

theorem tendsto_weak_of_laplace (hf : ∀ t, laplace Q t ≠ ⊤)
    (h : ∀ t, Tendsto (fun i => laplace (P i) t) l (𝓝 (laplace Q t))) :
    Tendsto P l (𝓝 Q) := by
  have hh : Tendsto (fun i => envelope (P i)) l (𝓝 (envelope Q)) := (h 1).add (h (-1))
  have hq : envelope Q < ⊤ := ENNReal.add_lt_top.mpr
    ⟨lt_top_iff_ne_top.mpr (hf 1),lt_top_iff_ne_top.mpr (hf (-1))⟩
  obtain ⟨C,hC,ht⟩ := exists_between hq
  refine (laplace_compact ht.ne).le_nhds_of_unique_clusterPt (l := map P l) ?_ ?_
  · exact mem_map.mpr ((hh.eventually (gt_mem_nhds hC)).mono fun i hi =>
      subset_closure (show P i ∈ {R : ProbabilityMeasure ℝ | envelope R ≤ C} from hi.le))
  intro R _ hR
  have : NeBot (𝓝 R ⊓ map P l) := hR
  have hm (t : ℝ) : Tendsto (fun p => laplace p t) (𝓝 R ⊓ map P l) (𝓝 (laplace Q t)) :=
    (tendsto_map'_iff.mpr (h t)).mono_left inf_le_right
  symm
  exact laplace_ext hf (fun t => (cluster_laplace_eq (P := id) (Q := R)
    (tendsto_id.mono_left inf_le_left) (hm t) (hm (2*t)) (hf _)).symm)

theorem tendsto_weak_gaussian {v : ℝ≥0}
    (h : ∀ t, Tendsto (fun i => laplace (P i) t) l (𝓝 (ENNReal.ofReal (exp ((v:ℝ)*t^2/2))))) :
    Tendsto P l (𝓝 (centered v)) := by
  refine tendsto_weak_of_laplace
      (fun t => by rw [gaussian_transform_eq];exact ENNReal.ofReal_ne_top) ?_
  intro t
  rw [gaussian_transform_eq]
  exact h t

end NonparametricBayes.FractionalPosterior
