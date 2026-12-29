/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.PathLimit
import NonparametricBayes.Survival.CoxFamily

/-! # Joint limits of families of functionals in the Cox model, for data sequences
A family of linear functionals of the coefficient and the baseline hazard rate converges jointly under the posterior law to a Gaussian process. The index set is a totally bounded space, and the family is equicontinuous in probability. The covariance is the covariance of the efficient limit in Ning and Castillo, arXiv:2205.12489v3, Theorems 1 and 2, pp. 12–14 of the PDF.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal Topology
noncomputable section
namespace NonparametricBayes.CoxSequence
open HazardExpansion HazardLaplace HazardPath CoxExpansion CoxPairing CoxFunctional CoxDirection CoxMarginal CoxFamily TiltPosterior PathLimit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The ratio of the integrals in the condition (C1) for a functional with its direction. -/
def ratioAt {Θ : Type*} [MeasurableSpace Θ] {n : ℕ} (Pi : Measure Θ) (th : Θ → V) (lam : Θ → ℝ → ℝ) (A : Set Θ) (J : ℕ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (x : Index V) : ℝ≥0∞ :=
  changeRatio Pi (logLikelihood d th lam) A (movedLikelihood d th lam x.2.2 (projection J M x.2.2 x.2.1) 1)

/-- The score of the projection error. -/
def gapAt {n : ℕ} (θ₀ : V) (l₀ : ℝ → ℝ) (J : ℕ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (x : Index V) : ℝ :=
  coxScore unit θ₀ l₀ d x.2.2 (projection J M x.2.2 x.2.1)-coxScore unit θ₀ l₀ d x.2.2 (least M x.2.2 x.2.1)

/-- The scaled and centered functional. -/
def valueAt {n : ℕ} (θ₀ : V) (l₀ : ℝ → ℝ) (M : Moments V) (d : Fin n → ℝ × Bool × V) (x : Index V) (θ : V) (l : ℝ → ℝ) : ℝ := scaled θ₀ l₀ M d x.1 x.2.1 x.2.2 θ l

theorem moved_smul_eq {Θ : Type*} {n : ℕ} {M : Moments V} {C m L : ℝ} (h : Smooth M C m L)
    (d : Fin n → ℝ × Bool × V) (th : Θ → V) (lam : Θ → ℝ → ℝ) (J : ℕ) (r : ℝ) (x : Index V) :
    movedLikelihood d th lam (r • x).2.2 (projection J M (r • x).2.2 (r • x).2.1) 1 = movedLikelihood d th lam x.2.2 (projection J M x.2.2 x.2.1) r := by
  obtain ⟨w,b,a⟩ := x
  funext θ
  have e₁ : (1/√(n : ℝ)) • (r • a) = (r/√(n : ℝ)) • a := by
    rw [smul_smul]
    congr 1
    ring
  have e₂ : tilt (lam θ) (projection J M (r • a) fun y => r*b y) (1/√(n : ℝ)) = tilt (lam θ) (projection J M a b) (r/√(n : ℝ)) := by
    rw [projection_smul h]
    funext y
    simp only [tilt]
    congr 3
    ring
  change coxLik unit d (th θ-(1/√(n : ℝ)) • (r • a)) (tilt (lam θ) (projection J M (r • a) fun y => r*b y) (1/√(n : ℝ))) = coxLik unit d (th θ-(r/√(n : ℝ)) • a) (tilt (lam θ) (projection J M a b) (r/√(n : ℝ)))
  rw [e₁,e₂]

variable [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {Θ : ℕ → Type*} [∀ n, MeasurableSpace (Θ n)] {Pi : ∀ n, Measure (Θ n)} {th : ∀ n, Θ n → V} {lam : ∀ n, Θ n → ℝ → ℝ} {A : ∀ n, Set (Θ n)} {K : ℕ → ℕ} {θ₀ : V} {l₀ : ℝ → ℝ} {M : Moments V} {C m L c κ : ℝ} {ε : ℕ → ℝ} {δ : ℝ} {N : ℕ → ℕ} {d : ∀ j, Fin (N j) → ℝ × Bool × V}

section
variable (h : Scheme Pi th lam A K θ₀ l₀ M C m L c κ ε) (hd : Typical Pi th lam A θ₀ M c δ N d)
include h hd

omit [SecondCountableTopology V] in
/-- The expansion for a combination of functionals. -/
theorem combination_expansion {k : ℕ} {x : Fin k → Index V} (hx : ∀ i, Admissible K l₀ M ε (x i).1 (x i).2.1 (x i).2.2)
    (hg : ∀ i, Tendsto (fun j => gapAt θ₀ l₀ (K (N j)) M (d j) (x i)) atTop (𝓝 0))
    (hr : ∀ q : Fin k → ℚ, Tendsto (fun j => ratioAt (Pi (N j)) (th (N j)) (lam (N j)) (A (N j)) (K (N j)) M (d j) (∑ i, (q i : ℝ) • x i)) atTop (𝓝 1)) (q : Fin k → ℚ) :
    Expansion (fun j => Pi (N j)) (fun j => logLikelihood (d j) (th (N j)) (lam (N j))) (fun j => A (N j)) (fun j θ => valueAt θ₀ l₀ M (d j) (∑ i, (q i : ℝ) • x i) (th (N j) θ) (lam (N j) θ))
      (fun r j => movedLikelihood (d j) (th (N j)) (lam (N j)) (∑ i, (q i : ℝ) • x i).2.2 (projection (K (N j)) M (∑ i, (q i : ℝ) • x i).2.2 (∑ i, (q i : ℝ) • x i).2.1) r) (∑ i, ∑ j, (q i : ℝ)*q j*covariance l₀ M (x i) (x j)) := by
  have hs := admissible_sum h.smooth h.integrable_true Finset.univ (fun i => (q i : ℝ)) hx
  rw [← information_sum h.smooth h.integrable_true Finset.univ (fun i => (q i : ℝ)) hx]
  refine expansion h hd hs ?_ fun r => ?_
  · have e (j : ℕ) :=
      coxScore_sub_coxScore_eq h.smooth h.integrable_true θ₀ (d j) (K (N j)) Finset.univ
        (fun i => (q i : ℝ)) hx
    simp only [e]
    have := tendsto_finsetSum Finset.univ fun i _ => (hg i).const_mul (q i : ℝ)
    simp only [mul_zero,Finset.sum_const_zero] at this
    exact this
  · refine (hr fun i => r*q i).congr fun j => ?_
    have e₁ : ∑ i, (((r*q i : ℚ)) : ℝ) • x i = (r : ℝ) • ∑ i, (q i : ℝ) • x i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.cast_mul,mul_smul]
    rw [e₁,ratioAt,moved_smul_eq h.smooth]

omit [SecondCountableTopology V] in
theorem isProbabilityMeasure_posterior (j : ℕ) :
    IsProbabilityMeasure (posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j)))) :=
  TiltPosterior.isProbabilityMeasure_posterior
      (mass_ne_zero (h.prior_ne_zero _)
        (measurable_logLikelihood (h.measurable_vector _) (h.measurable _) _)) (hd.finite j)

omit [SecondCountableTopology V] in
/-- The joint weak limit of a family of functionals. -/
theorem exists_family {T : Type*} [PseudoMetricSpace T] [Nonempty T]
    (hT : TotallyBounded (univ : Set T)) {D : Set T} (hD : Dense D) {x : T → Index V}
      (hx : ∀ t ∈ D, Admissible K l₀ M ε (x t).1 (x t).2.1 (x t).2.2)
    (hV : Continuous (Function.uncurry fun s t => covariance l₀ M (x s) (x t))) {X : ∀ j, Θ (N j) → LInf T} (hm : ∀ j t, Measurable fun θ => X j θ t)
    (hX : ∀ t ∈ D, ∀ᶠ j in atTop, ∀ θ, X j θ t = valueAt θ₀ l₀ M (d j) (x t) (th (N j) θ) (lam (N j) θ))
    (hg : ∀ t ∈ D, Tendsto (fun j => gapAt θ₀ l₀ (K (N j)) M (d j) (x t)) atTop (𝓝 0))
    (hr : ∀ k (s : Fin k → T), (∀ i, s i ∈ D) → ∀ q : Fin k → ℚ, Tendsto (fun j => ratioAt (Pi (N j)) (th (N j)) (lam (N j)) (A (N j)) (K (N j)) M (d j) (∑ i, (q i : ℝ) • x (s i))) atTop (𝓝 1))
    (he : AsymptoticallyEquicontinuous (fun j => posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j)))) X atTop) :
    ∃ Q : Measure (LInf T), IsProbabilityMeasure Q ∧ (∀ η : ℝ, 0 < η → ∃ S : Set (LInf T), IsCompact S ∧ ENNReal.ofReal (1-η) ≤ Q S) ∧
      (∀ k (s : Fin k → T), Q.map (coordVec s) = multivariateGaussian 0 (Matrix.of fun i j => covariance l₀ M (x (s i)) (x (s j)))) ∧ WeakConv (fun j => posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j)))) X atTop Q := by
  have hp := isProbabilityMeasure_posterior h hd
  refine exists_isProbabilityMeasure (D := D) (V := fun s t => covariance l₀ M (x s) (x t)) hT hm hD
      hV (fun s t => covariance_comm h.smooth _ _) he fun k s hs v => ?_
  have hxs (i : Fin k) := hx (s i) (hs i)
  have E := combination_expansion h hd (x := fun i => x (s i)) hxs (fun i => hg _ (hs i)) (hr k s hs)
  have hXs : ∀ᶠ j in atTop, ∀ i θ, X j θ (s i) = valueAt θ₀ l₀ M (d j) (x (s i)) (th (N j) θ) (lam (N j) θ) := eventually_all.mpr fun i => hX _ (hs i)
  have sums (q : Fin k → ℝ) (j : ℕ) (θ : Θ (N j)) : valueAt θ₀ l₀ M (d j) (∑ i, q i • x (s i)) (th (N j) θ) (lam (N j) θ) = ∑ i, q i*valueAt θ₀ l₀ M (d j) (x (s i)) (th (N j) θ) (lam (N j) θ) :=
    scaled_sum h.smooth h.integrable_true θ₀ (d j) (th (N j) θ) (h.integrable _ θ) Finset.univ q hxs
  refine tendsto_char_rational_bounded hm (fun η hη => ?_) (fun q => ?_) v
  · -- the coordinates are bounded in probability
    have b (i : Fin k) : ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ j in atTop, posterior (Pi (N j)) (logLikelihood (d j) (th (N j)) (lam (N j))) {θ | R < |valueAt θ₀ l₀ M (d j) (x (s i)) (th (N j) θ) (lam (N j) θ)|} ≤ ENNReal.ofReal (η/(k+1)) := by
      obtain ⟨R,hR,hb⟩ := (E (_root_.Pi.single i 1)).exists_bounded (by positivity : 0 < η/(k+1))
      refine ⟨R,hR,hb.mono fun j hj => ?_⟩
      have e (θ : Θ (N j)) : valueAt θ₀ l₀ M (d j) (∑ a, ((_root_.Pi.single i 1 : Fin k → ℚ) a : ℝ) • x (s a)) (th (N j) θ) (lam (N j) θ) = valueAt θ₀ l₀ M (d j) (x (s i)) (th (N j) θ) (lam (N j) θ) := by
        congr 1
        rw [Finset.sum_eq_single i]
        · rw [_root_.Pi.single_eq_same,Rat.cast_one,one_smul]
        · intro a _ ha
          rw [_root_.Pi.single_eq_of_ne ha,Rat.cast_zero,zero_smul]
        · exact fun h' => absurd (Finset.mem_univ i) h'
      simp only [e] at hj
      exact hj
    choose R hR hb using b
    refine ⟨∑ i, R i,Finset.sum_nonneg fun i _ => hR i,?_⟩
    filter_upwards [hXs,eventually_all.mpr hb] with j h₁ h₂
    refine (measure_mono (t := ⋃ i, {θ | R i < |valueAt θ₀ l₀ M (d j) (x (s i)) (th (N j) θ) (lam (N j) θ)|}) ?_).trans ((measure_iUnion_le _).trans ?_)
    · rintro θ ⟨i,hi⟩
      refine mem_iUnion.mpr ⟨i,?_⟩
      rw [h₁ i θ] at hi
      exact (Finset.single_le_sum (fun a _ => hR a) (Finset.mem_univ i)).trans_lt hi
    · rw [tsum_fintype]
      refine (Finset.sum_le_sum fun i _ => h₂ i).trans ?_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc',div_le_iff₀ (by positivity)]
      nlinarith
  · refine (E q).tendsto_normal.congr' ?_
    filter_upwards [hXs] with j h₁
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    change Complex.exp ((valueAt θ₀ l₀ M (d j) (∑ i, (q i : ℝ) • x (s i)) (th (N j) θ) (lam (N j) θ) : ℂ)*Complex.I) = Complex.exp (((∑ i, (q i : ℝ)*X j θ (s i) : ℝ) : ℂ)*Complex.I)
    rw [sums]
    simp only [h₁]

end
end NonparametricBayes.CoxSequence
