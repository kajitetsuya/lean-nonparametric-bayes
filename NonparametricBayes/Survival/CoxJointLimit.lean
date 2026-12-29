/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.CoxTypicality

/-! # The joint Bernstein–von Mises theorem for linear functionals in the Cox model
Theorem 1 of Ning and Castillo, arXiv:2205.12489v3, p. 12 of the PDF, for any finite family of linear functionals of the coefficient and the baseline hazard rate. The bounded-Lipschitz distance between the posterior law of the scaled functionals with the efficient centering and a Gaussian law tends to zero in probability.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open EmpiricalProcess.CubeRoot (toLInf toLInf_apply)
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.CoxJointLimit
open HazardPath CoxExpansion CoxPairing CoxDirection CoxMarginal CoxFamily CoxScore CoxMoments CoxSequence CoxTypicality HazardDonsker LimitTransfer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scaled and centered functionals. -/
def values {T : Type*} {n : ℕ} (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (x : T → Index V) (θ : V) (l : ℝ → ℝ) : LInf T := toLInf fun t => valueAt θ₀ l₀ M d (x t) θ l

theorem values_apply {T : Type*} [Finite T] {n : ℕ} (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (x : T → Index V) (θ : V) (l : ℝ → ℝ) (t : T) : values θ₀ l₀ M d x θ l t = valueAt θ₀ l₀ M d (x t) θ l :=
  toLInf_apply (f := fun t => valueAt θ₀ l₀ M d (x t) θ l) (finite_range _).bddAbove t

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {th : ∀ n, Θ n → V} {lam : ∀ n, Θ n → ℝ → ℝ} {A : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {θ₀ : V} {l₀ : ℝ → ℝ} {C m L c κ R ρ : ℝ} {ε : ℕ → ℝ} {P : Measure (ℝ × Bool × V)} [IsProbabilityMeasure P]

/-- Ning and Castillo, Theorem 1, for a finite family of functionals. -/
theorem bernstein_von_mises_finite {T : Type*} [Finite T] [Nonempty T] (hD : Design P c R ρ)
    (hP : Compensated P unit θ₀ l₀) (h : Scheme Pi th lam A K θ₀ l₀ (population θ₀ P) C m L c κ ε)
      {x : T → Index V} (hx : ∀ t, Admissible K l₀ (population θ₀ P) ε (x t).1 (x t).2.1 (x t).2.2)
    (hc : Conditions P Pi th lam A K (population θ₀ P) (univ : Set T) x) :
    ∃ Q : Measure (LInf T), GaussianLimit (fun s t => covariance l₀ (population θ₀ P) (x s) (x t)) Q ∧
      ∀ η : ℝ, 0 < η → Tendsto (fun n => (Measure.pi fun _ : Fin n => P) {d | η < distance (TiltPosterior.posterior (Pi n) (logLikelihood d (th n) (lam n))) (fun θ => values θ₀ l₀ (population θ₀ P) d x (th n θ) (lam n θ)) Q}) atTop (𝓝 0) := by
  have := Fintype.ofFinite T
  let f : T → ℝ := fun t => ((Fintype.equivFin T t : ℕ) : ℝ)
  have hf : Function.Injective f := fun s t hst => (Fintype.equivFin T).injective (Fin.ext (Nat.cast_injective hst))
  let mT : MetricSpace T := MetricSpace.induced f hf inferInstance
  have sep (s t : T) (hst : dist s t < 1) : s = t := by
    refine hf ?_
    have h₁ : |f s-f t| < 1 := hst
    have h₂ : |((Fintype.equivFin T s : ℕ) : ℤ)-((Fintype.equivFin T t : ℕ) : ℤ)| < 1 := by
      have e : (((|((Fintype.equivFin T s : ℕ) : ℤ)-((Fintype.equivFin T t : ℕ) : ℤ)| : ℤ)) : ℝ) = |f s-f t| := by
        rw [Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      rw [← e] at h₁
      exact_mod_cast h₁
    have h₃ := Int.abs_lt_one_iff.mp h₂
    change (((Fintype.equivFin T s : ℕ)) : ℝ) = ((Fintype.equivFin T t : ℕ) : ℝ)
    exact_mod_cast sub_eq_zero.mp h₃
  refine exists_in (C := fun k n => good Pi th lam A K θ₀ l₀ (population θ₀ P) c x n k)
      (U := fun r n => closeData θ₀ P r n)
        (tendsto_measure_pi_compl_good h hP hD.covariate (fun t _ => hx t) hc)
          (fun η hη => exists_eventually_close_likely_le hD θ₀ hη) fun r N hN d hd hu => ?_
  obtain ⟨a,ha,h₁,h₂⟩ := typical h hN hd (by positivity) hu
  have hp := isProbabilityMeasure_posterior h ha
  obtain ⟨Q,q₁,q₂,q₃,q₄⟩ :=
      exists_family h ha (T := T) finite_univ.totallyBounded (D := univ) dense_univ (x := x)
        (fun t _ => hx t) continuous_of_discreteTopology
          (X := fun j θ => values θ₀ l₀ (population θ₀ P) (d (j+a)) x (th (N (j+a)) θ)
            (lam (N (j+a)) θ))
    (fun j t => by
      simp only [values_apply]
      exact measurable_scaled (h.measurable_vector _) (h.measurable _) h.measurable_true (hx t).measurable θ₀ _ _ _ _)
    (fun t _ => Eventually.of_forall fun j θ => values_apply _ _ _ _ _ _ _ t)
    (fun t _ => by
      have h₃ := h₂ ⟨1,fun _ => ⟨t,mem_univ t⟩,fun _ => 1⟩
      simpa [combined] using h₃)
    (fun k s hs q => h₁ ⟨k,fun i => ⟨s i,hs i⟩,q⟩)
    (fun η ζ hη hζ => ⟨1,one_pos,by
      have e (j : ℕ) : {θ : Θ (N (j+a)) | ∃ s t : T, dist s t < 1 ∧ η < |values θ₀ l₀ (population θ₀ P) (d (j+a)) x (th (N (j+a)) θ) (lam (N (j+a)) θ) s-values θ₀ l₀ (population θ₀ P) (d (j+a)) x (th (N (j+a)) θ) (lam (N (j+a)) θ) t|} = ∅ := by
        refine eq_empty_of_forall_notMem fun θ ⟨s,t,hst,hη'⟩ => ?_
        rw [sep s t hst,sub_self,abs_zero] at hη'
        exact absurd hη' (not_lt.mpr hη.le)
      simp only [e,measure_empty,limsup_const]
      exact ENNReal.ofReal_pos.mpr hζ⟩)
  exact ⟨a,Q,⟨q₁,q₂,q₃⟩,hp,q₄⟩

end NonparametricBayes.CoxJointLimit
