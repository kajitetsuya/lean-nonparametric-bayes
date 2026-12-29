/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.ChartDivergence

/-! # The divergence theorem on a manifold with a density
Rosa (2026), arXiv:2609.37939v1, Section 2.1 and the proof of Lemma 1, PDF p. 4–8. A smooth partition of unity extends the divergence theorem from one chart to the manifold. So the divergence in coordinates of the paper is a divergence in the sense of the divergence theorem, for every measure with a positive, continuously differentiable density in every chart.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Manifold ContDiff
namespace NonparametricBayes.ManifoldDivergence
open VectorFields ChartDivergence

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

theorem along_add {V : ∀ x : M, TangentSpace I x} {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ,ℝ) 1 g) (x : M) : along V (fun x => f x+g x) x = along V f x+along V g x := by
  have h := along_sub_mul (V := V) (c := -1) hf hg x
  simpa using h

/-- A continuously differentiable function with compact support is a finite sum of functions with support in one chart. -/
theorem exists_split [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) 1 χ) (hc : HasCompactSupport χ) :
    ∃ (ι : Type u) (F : Finset ι) (f : ι → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ,ℝ) 1 (f i) ∧ HasCompactSupport (f i) ∧ ∃ p : M, tsupport (f i) ⊆ (extChartAt I p).source) ∧ ∀ x, χ x = ∑ i ∈ F, f i x := by
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed I (isClosed_tsupport χ)
  have hF : {i | (Function.support (f i) ∩ tsupport χ).Nonempty}.Finite := f.locallyFinite.finite_nonempty_inter_compact hc.isCompact
  refine ⟨tsupport χ,hF.toFinset,fun i x => f i x*χ x,fun i => ⟨contMDiff_mul ((f i).contMDiff.of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by exact_mod_cast le_top)) hχ,hc.mul_left,(i : M),?_⟩,fun x => ?_⟩
  · rw [extChartAt_source]
    exact (closure_mono (Function.support_mul_subset_left _ _)).trans (hf i)
  · rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport χ
    · have h₁ : ∑ᶠ i, f i x = ∑ i ∈ hF.toFinset, f i x := finsum_eq_sum_of_support_subset _ fun i hi => by
        rw [Finite.coe_toFinset]
        exact ⟨x,hi,hx⟩
      rw [← h₁,f.sum_eq_one hx,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

/-- **The divergence theorem.** The divergence in coordinates is a divergence with respect to the measure. -/
theorem isDivergence [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {V : ∀ x : M, TangentSpace I x} {δ : M → ℝ} (hV : haveI := IsManifold.of_le (I := I) (M := M) (m := 1) (n := ∞) (by exact_mod_cast le_top); Continuous fun x => (⟨x,V x⟩ : TangentBundle I M)) (hδ : Continuous δ) {ρ : M → E → ℝ} (h : ∀ p, Coordinates ν μ V δ p (ρ p)) :
    IsDivergence μ V δ := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  refine ⟨hδ,fun χ hχ hc => ?_⟩
  obtain ⟨ι,F,f,hf,hs⟩ := exists_split hχ hc
  have hi (i : ι) : Integrable (fun x => along V (f i) x+f i x*δ x) μ := by
    refine ((continuous_along hV (hf i).1).add ((hf i).1.continuous.mul hδ)).integrable_of_hasCompactSupport ((hf i).2.1.mono' fun x hx => ?_)
    by_contra h₁
    refine hx ?_
    change along V (f i) x+f i x*δ x = 0
    rw [along_support x h₁,image_eq_zero_of_notMem_tsupport h₁,zero_mul,add_zero]
  have h₁ (G : Finset ι) : ContMDiff I 𝓘(ℝ,ℝ) 1 (fun x => ∑ i ∈ G, f i x) ∧ ∀ x, along V (fun x => ∑ i ∈ G, f i x) x = ∑ i ∈ G, along V (f i) x := by
    classical
    induction G using Finset.induction_on with
    | empty => exact ⟨by simpa using contMDiff_const,fun x => by
        simp only [Finset.sum_empty,along,mfderiv_const]
        rfl⟩
    | insert i G hiG ih =>
      have h₂ : (fun x => ∑ j ∈ insert i G, f j x) = fun x => f i x+∑ j ∈ G, f j x := funext fun x => Finset.sum_insert hiG
      rw [h₂]
      exact ⟨(contDiff_add (𝕜 := ℝ) (F := ℝ)).comp_contMDiff ((hf i).1.prodMk_space ih.1),fun x => by rw [along_add (hf i).1 ih.1,ih.2,Finset.sum_insert hiG]⟩
  have h₂ : (fun x => along V χ x+χ x*δ x) = fun x => ∑ i ∈ F, (along V (f i) x+f i x*δ x) := funext fun x => by
    have h₃ : χ = fun x => ∑ i ∈ F, f i x := funext hs
    rw [h₃,(h₁ F).2,Finset.sum_add_distrib,Finset.sum_mul]
  rw [h₂,integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨p,hp⟩ := (hf i).2.2
  exact (h p).integral_along_add_eq_zero hV hδ (hf i).1 (hf i).2.1 hp

end NonparametricBayes.ManifoldDivergence
end
