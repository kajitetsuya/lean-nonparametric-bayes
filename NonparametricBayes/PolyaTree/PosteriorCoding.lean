/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.PolyaTree.CodedTree
public import NonparametricBayes.PolyaTree.ParameterPosterior

/-! # Transferring posterior versions through a generating code
GV (2017), §§1.3 and 3.5, pp. 6–7 and 37–41.
The map on observations generates their σ-field. The map on
parameters can discard information unneeded by the coded model.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace NonparametricBayes
variable {Θ Ξ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {π : Measure Θ} [IsProbabilityMeasure π]
    {K : Kernel Θ X} [IsMarkovKernel K] {L : Kernel Ξ Y} [IsMarkovKernel L]
    {g : Θ → Ξ} {f : X → Y}

omit [IsProbabilityMeasure π] [IsMarkovKernel K] [IsMarkovKernel L] in
theorem mapped_predictive_eq (hg : Measurable g) (hf : Measurable f)
    (he : ∀ θ, (K θ).map f = L (g θ)) :
    (K ∘ₘ π).map f = L ∘ₘ π.map g := by
  ext s hs
  rw [Measure.map_apply hf hs,Measure.bind_apply (hf hs) K.aemeasurable,
    Measure.bind_apply hs L.aemeasurable,lintegral_map (L.measurable_coe hs) hg]
  exact lintegral_congr fun θ => by rw [← he θ,Measure.map_apply hf hs]

theorem posterior_generating_map
    [MeasurableSpace.CountableOrCountablyGenerated X Ξ]
    (hg : Measurable g) (hf : Measurable f) (hc : mX = mY.comap f)
    (he : ∀ θ, (K θ).map f = L (g θ))
    {R : Kernel X Θ} [IsMarkovKernel R] {S : Kernel Y Ξ} [IsMarkovKernel S]
    (hR : IsPosterior π K R) (hS : IsPosterior (π.map g) L S)
    {P : Measure X} (hp : P.map f ≪ L ∘ₘ π.map g) :
    ∀ᵐ x ∂P, (R x).map g = S (f x) := by
  have hd := mapped_predictive_eq (π := π) hg hf he
  rw [← hd] at hp
  have ht := absolutelyContinuous_of_generating_map hf hc hp
  have hG := Kernel.IsMarkovKernel.map R hg
  have hh : (K ∘ₘ π) ⊗ₘ (R.map g) = (K ∘ₘ π) ⊗ₘ (S.comap f hf) := by
    apply Measure.ext_prod
    intro A B hA hB
    obtain ⟨U,hU,rfl⟩ := (show MeasurableSet[mY.comap f] A from hc.le A hA)
    have h₁ := congrArg (fun m : Measure (X × Θ) => m ((f ⁻¹' U) ×ˢ (g ⁻¹' B))) (show
      (K ∘ₘ π) ⊗ₘ R = (π ⊗ₘ K).map Prod.swap from hR)
    have h₂ := congrArg (fun m : Measure (Y × Ξ) => m (U ×ˢ B)) (show
      (L ∘ₘ π.map g) ⊗ₘ S = (π.map g ⊗ₘ L).map Prod.swap from hS)
    simp only [Measure.compProd_apply_prod (hf hU) (hg hB),Measure.map_apply measurable_swap
      ((hf hU).prod (hg hB)),preimage_swap_prod,Measure.compProd_apply_prod (hg hB) (hf hU)] at h₁
    simp only [Measure.compProd_apply_prod hU hB,Measure.map_apply measurable_swap (hU.prod hB),
      preimage_swap_prod,Measure.compProd_apply_prod hB hU] at h₂
    rw [← hd,setLIntegral_map hU (S.measurable_coe hB) hf,setLIntegral_map hB (L.measurable_coe hU) hg] at h₂
    rw [Measure.compProd_apply_prod (hf hU) hB,Measure.compProd_apply_prod (hf hU) hB]
    simp_rw [Kernel.map_apply' _ hg _ hB,Kernel.comap_apply]
    exact h₁.trans ((lintegral_congr (fun θ => by rw [← he θ,Measure.map_apply hf hU])).trans h₂.symm)
  filter_upwards [ht.ae_le (Kernel.ae_eq_of_compProd_eq hh)] with x hx
  rw [← Kernel.map_apply R hg, hx,Kernel.comap_apply]

theorem tvDist_generating_map (hf : Measurable f) (hc : mX = mY.comap f)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist (P.map f) (Q.map f) = tvDist P Q := by
  let M := ((2:ℝ≥0∞)⁻¹) • (P+Q)
  have hM : IsProbabilityMeasure M := by
    constructor
    simp only [M,smul_apply,smul_eq_mul,add_apply,measure_univ]
    rw [one_add_one_eq_two,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hp : P ≪ M := (Measure.AbsolutelyContinuous.rfl.add_right Q).smul_right (by simp)
  have hq : Q ≪ M := (Measure.AbsolutelyContinuous.rfl.add_right' P).smul_right (by simp)
  rw [tvDist_eq (hp.map hf) (hq.map hf),tvDist_eq hp hq]
  have hi : Measurable (fun y => |((P.map f).rnDeriv (M.map f) y).toReal -
      ((Q.map f).rnDeriv (M.map f) y).toReal|) := continuous_abs.measurable.comp
    (((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal))
  rw [integral_map hf.aemeasurable hi.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_generating_map_ae_eq hf hc hp,rnDeriv_generating_map_ae_eq hf hc hq]
    with x hx hy
  simp only [hx,hy]

theorem generating_map_product_eq (hf : Measurable f) (hc : mX = mY.comap f) (I : Type*) :
    MeasurableSpace.pi (X := fun _ : I => X) =
      (MeasurableSpace.pi (X := fun _ : I => Y)).comap (fun x i => f (x i)) := by
  refine le_antisymm ?_ (Measurable.comap_le (by fun_prop))
  refine le_trans MeasurableSpace.pi_eq_generateFrom_projections.le
    (MeasurableSpace.generateFrom_le ?_)
  rintro _ ⟨i,A,hA,rfl⟩
  obtain ⟨B,hB,rfl⟩ := (show MeasurableSet[mY.comap f] A from hc.le A hA)
  exact ⟨Function.eval i ⁻¹' B,(measurable_pi_apply i) hB,rfl⟩

end NonparametricBayes
