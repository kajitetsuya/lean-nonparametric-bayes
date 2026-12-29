/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Semiparametric.NoiseScale

/-! # Coupling on one finite-energy event
GV (2017), Theorem 12.16, pp. 384–385. A summable deterministic envelope for squared shifts suffices. The coefficients may be arbitrary pointwise convergent contractions.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.WhiteNoise

open scoped Topology
variable {J A : Type*} {w : J → ℝ≥0} {x : J → ℝ}
    {a b : J → ℝ} {d : J → ℝ}

theorem affine_envelope_le (ha : ∀ i, (w i:ℝ)*a i^2 ≤ d i)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (x : J → ℝ) (i : J) :
    (w i:ℝ)*(affine a b x i)^2 ≤ 2*(d i+(w i:ℝ)*x i^2) ∧
    (w i:ℝ)*(affine a b x i-x i)^2 ≤ 2*(d i+(w i:ℝ)*x i^2) := by
  have h (c : ℝ) (hc : c^2 ≤ 1) :
      (w i:ℝ)*(a i+c*x i)^2 ≤ 2*(d i+(w i:ℝ)*x i^2) := by
    have h1 : (a i+c*x i)^2 ≤ 2*(a i^2+x i^2) := by
      nlinarith only [sq_nonneg (a i-c*x i),mul_le_mul_of_nonneg_right hc (sq_nonneg (x i))]
    exact (mul_le_mul_of_nonneg_left h1 (w i).coe_nonneg).trans (by linarith [ha i])
  obtain ⟨h0,h1⟩ := hb i
  unfold affine
  rw [show a i+b i*x i-x i = a i+(b i-1)*x i by ring]
  exact ⟨h _ (by nlinarith),h _ (by nlinarith)⟩

theorem affine_support (ha : ∀ i, (w i:ℝ)*a i^2 ≤ d i)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Summable d) (hx : finiteEnergy w x) :
    finiteEnergy w (affine a b x) := by
  unfold finiteEnergy at *
  exact Summable.of_nonneg_of_le (fun i => by positivity)
    (fun i => (affine_envelope_le ha hb x i).1) ((hd.add hx).mul_left 2)

theorem tendsto_encode {l : Filter A} {u v : A → J → ℝ}
    (ha : ∀ n i, (w i:ℝ)*(u n i)^2 ≤ d i)
    (hb : ∀ n i, v n i ∈ Icc (0:ℝ) 1) (hd : Summable d) (hx : finiteEnergy w x)
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 0))
    (hv : ∀ i, Tendsto (fun n => v n i) l (𝓝 1)) :
    Tendsto (fun n => encode w (affine (u n) (v n) x)) l (𝓝 (encode w x)) := by
  unfold finiteEnergy at hx
  refine encode_tendsto ((hd.add hx).mul_left 2) hx
    (.of_forall fun n => affine_support (ha n) (hb n) hd hx) ?_
    (.of_forall fun n i => (affine_envelope_le (ha n) (hb n) x i).2)
  intro i
  simpa [affine] using (hu i).add ((hv i).mul_const (x i))

theorem tendsto_weak_affine [Countable J] [MeasurableSpace (Space J)] [BorelSpace (Space J)]
    {l : Filter A} [l.IsCountablyGenerated] {u v : A → J → ℝ}
    (hw : Summable (fun i => (w i:ℝ))) (hd : Summable d)
    (ha : ∀ n i, (w i:ℝ)*(u n i)^2 ≤ d i)
    (hb : ∀ n i, v n i ∈ Icc (0:ℝ) 1)
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 0))
    (hv : ∀ i, Tendsto (fun n => v n i) l (𝓝 1)) :
    Tendsto (fun n => encodedLaw w (sequenceLaw (u n) (fun i => squared (v n i))))
      l (𝓝 (encodedLaw w (standard J))) :=
  tendsto_encodedLaw_of_coupled (fun n => measurePreserving_affine (u n) (v n))
      (MeasurePreserving.id (standard J))
    ((ae_finiteEnergy_standard w hw).mono fun _ hx => tendsto_encode ha hb hd hx hu hv)

end NonparametricBayes.WhiteNoise
