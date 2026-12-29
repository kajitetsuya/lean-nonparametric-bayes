/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.GaussianProcess.CovarianceGap

/-! # Small balls for rescaled squared exponential processes
GV (2017), Theorem 11.57, p. 345. State the finite-dimensional
law by all scalar characteristic functions. Tests can be carried
out on any space whose metric controls evaluations on [0,1].
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal
namespace NonparametricBayes

def scaleGrid (k : ℕ) (i : Fin k) : Icc (0:ℝ) 1 :=
  ⟨(i.val:ℝ)/k,by
    have hi : (i.val:ℝ) < k := by exact_mod_cast i.isLt
    have hk := (Nat.cast_nonneg _).trans_lt hi
    exact ⟨by positivity,(div_le_one hk).mpr hi.le⟩⟩

theorem scaleGrid_eq (a : ℝ) (k : ℕ) (i : Fin k) :
    a * (scaleGrid k i : ℝ) = a/k * i.val := by
  change a*((i.val:ℝ)/k) = _
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → Ω → ℝ}

/-- Distributional specification of the centered stationary process.
Repeated evaluation points are allowed. -/
def SquaredExpField (P : Measure Ω) (W : ℝ → Ω → ℝ) :=
  (∀ x, Measurable (W x)) ∧
  ∀ (k : ℕ) (x t : Fin k → ℝ),
    (∫ ω, boxPhase t (fun i => W (x i) ω) ∂P) =
      (↑(Real.exp (-(gridVariance (fun i j => squaredExp (x i) (x j)) t)/2)) : ℂ)

omit [IsProbabilityMeasure P] in
theorem SquaredExpField.norm_integral_boxPhase_le_exp (h : SquaredExpField P W) {k : ℕ} {a : ℝ}
    (hk : 0 < k) (ha : 4*k ≤ a) (t : Fin k → ℝ) :
    ‖∫ ω, boxPhase t (fun i => W (a*(scaleGrid k i:ℝ)) ω) ∂P‖ ≤ Real.exp (-rowEnergy t/4) := by
  have hp : 4 ≤ a/k := (le_div_iff₀ (by positivity)).mpr ha
  have hh :=
      rowEnergy_div_two_le_gridVariance (fun i j : Fin k => squaredExp (a/k*i.val) (a/k*j.val))
    (fun i => by simp [squaredExp]) (fun _ _ => squaredExp_symm _ _) (squaredExp_row_le hp) t
  simp_rw [scaleGrid_eq]
  rw [h.2 k (fun i => a/k*i.val) t,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith)

theorem SquaredExpField.grid_box_le (h : SquaredExpField P W) {k : ℕ} {a r : ℝ}
    (hk : 0 < k) (ha : 4*k ≤ a) (hr : 0 < r) (y : Fin k → ℝ) :
    P {ω | ∀ i, |W (a*(scaleGrid k i:ℝ)) ω-y i| ≤ r} ≤
      ENNReal.ofReal ((boxConstant*r)^k) := by
  have he := box_image_le
    (X := fun ω i => W (a*(scaleGrid k i:ℝ)) ω)
    (Measurable.of_eval fun i => h.1 (a*(scaleGrid k i:ℝ))) (h.norm_integral_boxPhase_le_exp hk ha)
      y hr
  rwa [Fintype.card_fin] at he

variable {E : Type*} [PseudoMetricSpace E]

/-- The centers can be outside the sieve. No measurability is
required of the center family or of the evaluation maps. -/
theorem SquaredExpField.grid_cover_le (h : SquaredExpField P W) {k : ℕ} {a r : ℝ}
    (hk : 0 < k) (ha : 4*k ≤ a) (hr : 0 < r)
    (u : E → Icc (0:ℝ) 1 → ℝ)
    (hu : ∀ x y i, |u x i - u y i| ≤ dist y x)
    (X : Ω → E) (hx : ∀ᵐ ω ∂P, ∀ t, u (X ω) t = W (a*(t:ℝ)) ω)
    {S : Set E} (F : Finset E) (hf : ∀ x ∈ S, ∃ y ∈ F, dist y x ≤ r) :
    P (X ⁻¹' S) ≤ F.card * ENNReal.ofReal ((boxConstant*r)^k) := by
  let B := fun y : E => {ω | ∀ i, |W (a*(scaleGrid k i:ℝ)) ω-u y (scaleGrid k i)| ≤ r}
  have hs : X ⁻¹' S ≤ᵐ[P] ⋃ y ∈ F, B y := by
    filter_upwards [hx] with ω hω
    intro hw
    obtain ⟨y,hy,hd⟩ := hf _ hw
    refine mem_iUnion₂.mpr ⟨y,hy,fun i => ?_⟩
    rw [← hω]
    exact (hu _ _ _).trans hd
  refine ((measure_mono_ae hs).trans (measure_biUnion_finset_le F B)).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := F) fun y _ => h.grid_box_le hk ha hr (fun i => u y (scaleGrid k i)))

end NonparametricBayes
