/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Mixture.SigmaProduct
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Composition and domination of scaled standard Gaussians
GV (2017), §9.4.1, pp. 242–244. A linear combination of two
independent copies of standard noise is again scaled standard
noise. We work on any finite-dimensional real inner-product space.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal
namespace NonparametricBayes

theorem absolutelyContinuous_stdGaussian_euclideanSpace (I : Type*) [Fintype I] :
    stdGaussian (EuclideanSpace ℝ I) ≪ volume := by
  have h : Measure.pi (fun _ : I => gaussianReal 0 1) ≪
      Measure.pi (fun _ : I => (volume : Measure ℝ)) :=
    absolutelyContinuous_pi_sigma (fun _ => gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have he := PiLp.volume_preserving_toLp I
  rw [← map_pi_eq_stdGaussian,← he.map_eq]
  exact h.map he.measurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem absolutelyContinuous_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    stdGaussian E ≪ volume := by
  let b := stdOrthonormalBasis ℝ E
  have he := b.measurePreserving_repr_symm
  rw [← stdGaussian_map b.repr.symm,← he.map_eq]
  exact (absolutelyContinuous_stdGaussian_euclideanSpace _).map he.measurable

theorem absolutelyContinuous_map_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : s ≠ 0) :
    (stdGaussian E).map (s • ·) ≪ volume := by
  have h := (absolutelyContinuous_stdGaussian E).map (measurable_const_smul s)
  rw [Measure.map_addHaar_smul volume hs] at h
  exact h.trans Measure.smul_absolutelyContinuous

theorem map_fst_eq_map_stdGaussian {u v : ℝ} (he : v^2 = 1+u^2) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun z => z.1+u • z.2) =
      (stdGaussian E).map (v • ·) := by
  let G := stdGaussian E
  have hm : G ∗ (G.map (u • ·)) = (G.prod G).map (fun z => z.1+u • z.2) := by
    have hp := Measure.map_prod_map G G measurable_id (measurable_const_smul u)
    rw [Measure.map_id] at hp
    rw [Measure.conv,hp,Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  change (G.prod G).map (fun z => z.1+u • z.2) = G.map (v • ·)
  rw [← hm]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_conv,charFun_map_smul,charFun_map_smul]
  unfold G
  simp only [charFun_stdGaussian,← Complex.exp_add,norm_smul,Real.norm_eq_abs,
    Complex.ofReal_mul,mul_pow,← Complex.ofReal_pow,sq_abs,he,Complex.ofReal_add,
    Complex.ofReal_one]
  ring_nf

end NonparametricBayes
