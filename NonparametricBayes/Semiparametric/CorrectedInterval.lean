/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.CredibleCorrection

/-! # Corrected fractional intervals and their asymptotic size
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF pp. 20 and 43. The level parameter is δ, and the limiting variance is required to be positive. Fixed powers are included in the median result.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.FractionalPosterior

open scoped Topology

variable {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {K : ∀ i, Kernel (Ω i) ℝ} [∀ i, IsMarkovKernel (K i)]
    {s a : I → ℝ} {m c : ∀ i, Ω i → ℝ}
    {δ θ : ℝ} {v : ℝ≥0}

theorem efficient_interval (hv : 0 < v) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : ∀ᶠ i in l, 0 < s i) (ha : ∀ᶠ i in l, a i ∈ Ioc (0:ℝ) 1)
    (hm : ∀ i, Measurable (m i)) (hc : ∀ i, Measurable (c i))
    (hP : shapeLimit (outerLimit l P) (fun d => K d.1 d.2) (fun d => s d.1)
      (fun d => a d.1) (fun d => m d.1 d.2) v)
    (hZ : Tendsto (fun i => law (P i) ((scaled_measurable (s i) θ).comp (hm i))) l
      (𝓝 (centered v)))
    (he : Tendsto (fun d : Σ i, Ω i => scaled (s d.1) (m d.1 d.2) (c d.1 d.2))
      (outerLimit l P) (𝓝 0)) :
    Tendsto (fun i => (P i).real {x | θ ∈ region (K i x) (a i) (c i x) (δ/2) (1-δ/2)}) l
        (𝓝 (1-δ)) ∧
    Tendsto (fun d : Σ i, Ω i => s d.1*
      (corrected (K d.1 d.2) (a d.1) (c d.1 d.2) (1-δ/2) -
        corrected (K d.1 d.2) (a d.1) (c d.1 d.2) (δ/2)))
      (outerLimit l P) (𝓝 (2*inverseCDF (gaussianReal 0 v) (1-δ/2))) := by
  obtain ⟨h₁,h₂⟩ := hδ
  have hp : δ/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hq : 1-δ/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have ht := correction_coverage (K := K) hv hp hq (by linarith) hs ha hm hc hP hZ he
  rw [show 1-δ/2-δ/2 = 1-δ by ring] at ht
  exact ⟨ht,hP.tendsto_corrected_sub_corrected hv ((tendsto_outer_row l P).eventually hs)
    ((tendsto_outer_row l P).eventually (ha.mono fun _ h => h.1)) hp (fun d => c d.1 d.2)⟩

theorem tendsto_measureReal_setOf_mem_region (hv : 0 < v) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hs : ∀ᶠ i in l, 0 < s i) {k : ℝ} (hk : 0 < k) (ha : ∀ᶠ i in l, a i ∈ Icc k 1)
    (hm : ∀ i, Measurable (m i))
    (hP : shapeLimit (outerLimit l P) (fun d => K d.1 d.2) (fun d => s d.1)
      (fun d => a d.1) (fun d => m d.1 d.2) v)
    (hZ : Tendsto (fun i => law (P i) ((scaled_measurable (s i) θ).comp (hm i))) l
      (𝓝 (centered v))) :
    Tendsto (fun i => (P i).real {x | θ ∈ region (K i x) (a i)
      (inverseCDF (K i x) (1/2)) (δ/2) (1-δ/2)}) l (𝓝 (1-δ)) := by
  have ht := hP.tendsto_median hv ((tendsto_outer_row l P).eventually hs) hk
    ((tendsto_outer_row l P).eventually (ha.mono fun _ h => h.1))
  exact (efficient_interval (K := K) (c := fun i x => inverseCDF (K i x) (1/2))
    hv hδ hs (ha.mono fun _ h => ⟨hk.trans_le h.1,h.2⟩) hm
    (fun i => measurable_inverseCDF (K i) (by constructor <;> norm_num)) hP hZ ht).1

end NonparametricBayes.FractionalPosterior
