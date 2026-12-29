/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Dirichlet.StreamTail
public import NonparametricBayes.Dirichlet.StickTail
public import NonparametricBayes.Dirichlet.IndependentStick
public import NonparametricBayes.Dirichlet.DirichletProcess

/-! # Measurable stick draws on innovation streams
GV (2017), proof of Theorem 4.12, p. 72. The break and location can be
dependent within each innovation. No topological conditions on locations.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace NonparametricBayes
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {η : Measure Ω} [IsProbabilityMeasure η] {u : Ω → ℝ} {a : Ω → X}

/-- The measurable draw, with the first location as fallback if the
weights fail to sum to one. -/
def streamDraw (u : Ω → ℝ) (a : Ω → X) (z : ℕ → Ω) : ProbabilityMeasure X :=
  seriesDraw (a ∘ z) (stickMass (u ∘ z)) 0

theorem measurable_streamDraw (hu : Measurable u) (ha : Measurable a) :
    Measurable (streamDraw u a) :=
  measurable_seriesDraw (Measurable.of_eval fun i => ha.comp (measurable_pi_apply i))
    (measurable_stickMass.comp (Measurable.of_eval fun i => hu.comp (measurable_pi_apply i))) 0

/-- Exhaustion on the canonical infinite product. -/
theorem ae_tsum_stickMass_eq_one (hu : Measurable u) (hv : ∀ᵐ ω ∂η, u ω ∈ Ioc 0 1) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => η), (∑' i, stickMass (u ∘ z) i) = 1 := by
  let P := Measure.infinitePi (fun _ : ℕ => η)
  let V := fun i (z : ℕ → Ω) => u (z i)
  have hm (i) : Measurable (V i) := hu.comp (measurable_pi_apply i)
  have he (i) : P.map (fun z => z i) = η := Measure.infinitePi_map_eval _ _
  have ha (i) : ∀ᵐ z ∂P, V i z ∈ Ioc 0 1 := by
    have hh : ∀ᵐ ω ∂P.map (fun z => z i), u ω ∈ Ioc 0 1 := by rw [he]; exact hv
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hh
  have hs (i) : ∀ᵐ z ∂P, V i z ∈ Icc 0 1 := (ha i).mono fun _ h => ⟨h.1.le,h.2⟩
  have hi : iIndepFun V P := iIndepFun_infinitePi (P := fun _ : ℕ => η)
    (X := fun _ => u) (fun _ => hu)
  have hl (i) : P.map (V i) = η.map u := by
    change P.map (u ∘ (fun z => z i)) = _
    rw [← Measure.map_map hu (measurable_pi_apply i), he]
  have hp : 0 < P {z | 0 < V 0 z} := by
    have hh : ∀ᵐ z ∂P, z ∈ {z | 0 < V 0 z} := (ha 0).mono fun _ h => h.1
    refine pos_iff_ne_zero.mpr fun hz => ?_
    have hn : ∀ᵐ z ∂P, ¬ 0 < V 0 z := by rw [ae_iff]; simpa only [not_not] using hz
    obtain ⟨z,hz',hn'⟩ := (hh.and hn).exists
    exact hn' hz'
  have hsum := ae_hasSum_iid_stick_exhaustion hm hi hs (fun i => (hl i).trans (hl 0).symm) hp
  filter_upwards [ae_all_iff.mpr hs, hsum] with z hz hs' using tsum_stickMass_eq_one hz hs'

/-- Outside a single null set, both the full and shifted draw are
normalized. Splitting the first term then gives a measure identity. -/
theorem ae_streamDraw_split_mem_Ioc (hu : Measurable u) (hv : ∀ᵐ ω ∂η, u ω ∈ Ioc 0 1) (a : Ω → X) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ => η),
      u (z 0) ∈ Ioc 0 1 ∧
      (streamDraw u a z : Measure X) = ENNReal.ofReal (u (z 0)) • Measure.dirac (a (z 0)) +
        ENNReal.ofReal (1 - u (z 0)) •
          (streamDraw u a (fun k => z (k+1)) : Measure X) := by
  let P := Measure.infinitePi (fun _ : ℕ => η)
  let t := fun (z : ℕ → Ω) i => z (i+1)
  have ht : Measurable t := Measurable.of_eval fun i => measurable_pi_apply (i+1)
  have hm : P.map t = P :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => η) Nat.succ_injective
  have htail : ∀ᵐ z ∂P.map t, (∑' i, stickMass (u ∘ z) i) = 1 := by
    rw [hm]
    exact ae_tsum_stickMass_eq_one hu hv
  have h₀ : ∀ᵐ ω ∂P.map (fun z => z 0), u ω ∈ Ioc 0 1 := by
    rw [show P.map (fun z => z 0) = η from Measure.infinitePi_map_eval _ _]
    exact hv
  filter_upwards [ae_tsum_stickMass_eq_one hu hv, ae_of_ae_map ht.aemeasurable htail,
    ae_of_ae_map (measurable_pi_apply 0).aemeasurable h₀] with z hz ht' hv'
  refine ⟨hv', ?_⟩
  unfold streamDraw
  rw [seriesDraw_coe _ _ hz, seriesDraw_coe _ _ ht']
  exact atomicSeries_eq (v := u ∘ z) (a ∘ z) hv'.2

end NonparametricBayes
