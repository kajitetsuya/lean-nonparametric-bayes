/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.FractionalMedian

/-! # Coverage after correcting both endpoints
L’Huillier, Travis, Castillo, and Ray, arXiv:2301.08158v2, Theorem 3.1, PDF p. 20. The posterior law and the sampling law may be dependent through the data. The original interval convention is open on the left.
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
    {p q θ : ℝ} {v : ℝ≥0}

def region (R : Measure ℝ) (a c p q : ℝ) :=
  Ioc (corrected R a c p) (corrected R a c q)

theorem neg_scaled_mem_Ioc_scaled_iff_mem_Ioc {s : ℝ} (hs : 0 < s) (θ m u v : ℝ) :
    -scaled s θ m ∈ Ioc (scaled s m u) (scaled s m v) ↔ θ ∈ Ioc u v := by
  rw [show -scaled s θ m = s*(θ-m) by unfold scaled;ring]
  simp only [mem_Ioc,scaled,mul_lt_mul_iff_right₀ hs,mul_le_mul_iff_right₀ hs]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem scaled_coverage {u w : ∀ i, Ω i → ℝ} (hv : 0 < v) (hp : p ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (hs : ∀ᶠ i in l, 0 < s i)
    (hm : ∀ i, Measurable (m i)) (hu : ∀ i, Measurable (u i))
    (ho : ∀ᶠ i in l, ∀ x, u i x ≤ w i x)
    (hZ : Tendsto (fun i => law (P i) ((scaled_measurable (s i) θ).comp (hm i))) l
      (𝓝 (centered v)))
    (hl : Tendsto (fun d : Σ i, Ω i => scaled (s d.1) (m d.1 d.2) (u d.1 d.2))
      (outerLimit l P) (𝓝 (inverseCDF (gaussianReal 0 v) p)))
    (hh : Tendsto (fun d : Σ i, Ω i => scaled (s d.1) (m d.1 d.2) (w d.1 d.2))
      (outerLimit l P) (𝓝 (inverseCDF (gaussianReal 0 v) q))) :
    Tendsto (fun i => (P i).real {x | θ ∈ Ioc (u i x) (w i x)}) l (𝓝 (q-p)) := by
  let Z := fun i => scaled (s i) θ ∘ m i
  let B := fun (g : ∀ i, Ω i → ℝ) i (x : Ω i) => scaled (s i) (m i x) (g i x)
  have hm' (i) : Measurable (Z i) := (scaled_measurable (s i) θ).comp (hm i)
  have hZ' := tendsto_reverse_normal (P := P) (Z := Z) (v := v) hm' hZ
  have hB (i) : Measurable (B u i) := measurable_const.mul ((hu i).sub (hm i))
  have h₀ : ∀ᶠ i in l, ∀ x, B u i x ≤ B w i x := by
    filter_upwards [hs,ho] with i hi hj x
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hj x) (m i x)) hi.le
  have hg := pivot_coverage (P := P) (Q := centered v) (Z := fun i => -Z i)
    (L := B u) (U := B w) (fun i => (hm' i).neg) hZ'
    (gaussianReal_absolutelyContinuous 0 hv.ne') hp hq hB h₀ hl hh
  refine hg.congr' ?_
  filter_upwards [hs] with i hi
  apply congrArg (P i).real
  exact Set.ext fun x => neg_scaled_mem_Ioc_scaled_iff_mem_Ioc hi θ (m i x) (u i x) (w i x)

theorem correction_coverage (hv : 0 < v) (hp : p ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (hpq : p ≤ q)
    (hs : ∀ᶠ i in l, 0 < s i) (ha : ∀ᶠ i in l, a i ∈ Ioc (0:ℝ) 1)
    (hm : ∀ i, Measurable (m i)) (hc : ∀ i, Measurable (c i))
    (hP : shapeLimit (outerLimit l P) (fun d => K d.1 d.2) (fun d => s d.1)
      (fun d => a d.1) (fun d => m d.1 d.2) v)
    (hZ : Tendsto (fun i => law (P i) ((scaled_measurable (s i) θ).comp (hm i))) l
      (𝓝 (centered v)))
    (he : Tendsto (fun d : Σ i, Ω i => scaled (s d.1) (m d.1 d.2) (c d.1 d.2))
      (outerLimit l P) (𝓝 0)) :
    Tendsto (fun i => (P i).real {x | θ ∈ region (K i x) (a i) (c i x) p q}) l (𝓝 (q-p)) := by
  let B := fun r i (x : Ω i) => corrected (K i x) (a i) (c i x) r
  have hB (i : I) : Measurable (B p i) := by
    unfold B corrected
    exact (hc i).add ((measurable_const (a := a i)).mul
      ((measurable_inverseCDF (K i) hp).sub (hc i)))
  have ho : ∀ᶠ i in l, ∀ x, B p i x ≤ B q i x := by
    filter_upwards [ha] with i hi x
    exact corrected_mono (K i x) hi.1.le (c i x) hp hq hpq
  have h₀ (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :=
    shapeLimit.tendsto_correct (c := fun d : Σ i, Ω i => c d.1 d.2) hP hv
      ((tendsto_outer_row l P).eventually hs) ((tendsto_outer_row l P).eventually ha) he hr
  have hh := scaled_coverage (P := P) (θ := θ) (m := m) (s := s)
    (u := B p) (w := B q) hv hp hq hs hm hB ho hZ (h₀ p hp) (h₀ q hq)
  exact hh

end NonparametricBayes.FractionalPosterior
