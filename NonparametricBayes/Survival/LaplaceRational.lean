/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.LaplaceTight

/-! # The continuity theorem with rational arguments
Convergence of real Laplace transforms at the rational numbers to a finite Laplace transform implies weak convergence. Only countably many limits are needed, which is useful when each limit holds in probability.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace NonparametricBayes.LaplaceRational
open FractionalPosterior

/-- The exponential at t is at most the sum of the exponentials at two arguments around t. -/
theorem expo_le {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) (x : ℝ) : expo t x ≤ expo a x+expo b x := by
  rcases le_total 0 x with hx | hx
  · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hx))).trans le_add_self
  · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ha hx))).trans le_self_add

/-- A Laplace transform that is finite at two arguments around t is continuous at t. -/
theorem tendsto_laplace {P : ProbabilityMeasure ℝ} {a b t : ℝ} (ha : a < t) (hb : t < b)
    (h₁ : laplace P a ≠ ⊤) (h₂ : laplace P b ≠ ⊤) :
      Tendsto (laplace P) (𝓝 t) (𝓝 (laplace P t)) := by
  refine tendsto_lintegral_filter_of_dominated_convergence (fun x => expo a x+expo b x) (Eventually.of_forall fun s => expo_measurable s) ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhds ha hb] with s hs
    exact ae_of_all _ fun x => expo_le hs.1.le hs.2.le x
  · rw [lintegral_add_left (expo_measurable a)]
    exact ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩
  · refine ae_of_all _ fun x => ?_
    have h : Continuous fun s : ℝ => expo s x := ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    exact h.tendsto t

/-- Laplace transforms that agree at the rational numbers agree everywhere, if one is finite. -/
theorem laplace_rational_eq {P Q : ProbabilityMeasure ℝ} (hf : ∀ t, laplace Q t ≠ ⊤)
    (h : ∀ q : ℚ, laplace P q = laplace Q q) (t : ℝ) : laplace P t = laplace Q t := by
  obtain ⟨a,-,ha⟩ := exists_rat_btwn (sub_one_lt t)
  obtain ⟨b,hb,-⟩ := exists_rat_btwn (lt_add_one t)
  have hP := tendsto_laplace (P := P) ha hb (by rw [h]; exact hf _) (by rw [h]; exact hf _)
  have hQ := tendsto_laplace (P := Q) ha hb (hf _) (hf _)
  have : NeBot (𝓝[range ((↑) : ℚ → ℝ)] t) := mem_closure_iff_nhdsWithin_neBot.mp (Rat.denseRange_cast t)
  refine tendsto_nhds_unique (hP.mono_left nhdsWithin_le_nhds : Tendsto (laplace P) (𝓝[range ((↑) : ℚ → ℝ)] t) _) ((hQ.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨q,rfl⟩ := hs
  exact (h q).symm

variable {A : Type*} {l : Filter A} {P : A → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}

theorem tendsto_weak_of_rational (hf : ∀ t, laplace Q t ≠ ⊤)
    (h : ∀ q : ℚ, Tendsto (fun i => laplace (P i) q) l (𝓝 (laplace Q q))) : Tendsto P l (𝓝 Q) := by
  have g₁ := h 1
  have g₂ := h (-1)
  push_cast at g₁ g₂
  have hh : Tendsto (fun i => envelope (P i)) l (𝓝 (envelope Q)) := g₁.add g₂
  have hq : envelope Q < ⊤ := ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (hf 1),lt_top_iff_ne_top.mpr (hf (-1))⟩
  obtain ⟨C,hC,ht⟩ := exists_between hq
  refine (laplace_compact ht.ne).le_nhds_of_unique_clusterPt (l := map P l) ?_ ?_
  · exact mem_map.mpr ((hh.eventually (gt_mem_nhds hC)).mono fun i hi => subset_closure (show P i ∈ {R : ProbabilityMeasure ℝ | envelope R ≤ C} from hi.le))
  intro R _ hR
  have : NeBot (𝓝 R ⊓ map P l) := hR
  have hm (q : ℚ) : Tendsto (fun p => laplace p q) (𝓝 R ⊓ map P l) (𝓝 (laplace Q q)) := (tendsto_map'_iff.mpr (h q)).mono_left inf_le_right
  symm
  refine laplace_ext hf fun t => (laplace_rational_eq hf (fun q => ?_) t).symm
  have h₂ := hm (2*q)
  push_cast at h₂
  exact cluster_laplace_eq (P := id) (Q := R) (tendsto_id.mono_left inf_le_left) (hm q) h₂ (hf _)

end NonparametricBayes.LaplaceRational
end
