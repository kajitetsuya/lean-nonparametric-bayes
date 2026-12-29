/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NonparametricBayes.Survival.JointLimit
import NonparametricBayes.Survival.HazardLimit
import NonparametricBayes.Survival.GaussianDensity

/-! # The Gaussian form of the joint limit in the Cox model
GV (2017), Theorem 13.36, p. 427. The local parameter h has a Gaussian law with the covariance operator A, and given h the limit process is a time-changed Brownian motion minus ⟨h,e(t)⟩. The joint law is Gaussian, and its covariances are explicit.
-/
open MeasureTheory ProbabilityTheory EmpiricalProcess Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
noncomputable section
namespace NonparametricBayes.CoxMixture
open JointLimit GaussianDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : ℝ} {ι : Type*}

/-- The covariances of the Brownian part. -/
def timePart (U : ℝ → ℝ) : Icc a b ⊕ ι → Icc a b ⊕ ι → ℝ := Sum.elim (fun s => Sum.elim (fun t => U (min (s : ℝ) t)) fun _ => 0) fun _ _ => 0

/-- The coefficients of the local parameter in the coordinates of the limit. -/
def direction (e : ℝ → E) (w : ι → E) : Icc a b ⊕ ι → E := Sum.elim (fun t => -e t) w

/-- The covariance function of the joint limit. The parameter has the covariance operator A, the covariance of the process at time t with ⟨w,h⟩ is -⟨e(t),A w⟩, and the covariance of the process at the times s and t is U(min(s,t))+⟨e(s),A e(t)⟩. -/
def covariance (U : ℝ → ℝ) (e : ℝ → E) (A : E → E) (w : ι → E) (p p' : Icc a b ⊕ ι) : ℝ := timePart U p p'+inner ℝ (direction e w p) (A (direction e w p'))

/-- The law of the joint limit: a tight Gaussian law with mean zero and the covariance function above. -/
structure IsJointLimit (U : ℝ → ℝ) (e : ℝ → E) (A : E → E) (w : ι → E) (ν : Measure (LInf (Icc a b ⊕ ι))) : Prop where
  probability : IsProbabilityMeasure ν
  tight : ∀ ε : ℝ, 0 < ε → ∃ K : Set (LInf (Icc a b ⊕ ι)), IsCompact K ∧ ENNReal.ofReal (1-ε) ≤ ν K
  marginals : ∀ k (c : Fin k → Icc a b ⊕ ι), ν.map (coordVec c) = multivariateGaussian 0 (Matrix.of fun i j => covariance U e A w (c i) (c j))

theorem IsJointLimit.unique {U : ℝ → ℝ} {e : ℝ → E} {A : E → E} {w : ι → E} {ν ν' : Measure (LInf (Icc a b ⊕ ι))} (h : IsJointLimit U e A w ν) (h' : IsJointLimit U e A w ν') : ν = ν' := by
  have := h.probability
  have := h'.probability
  exact measure_eq_of_map_coordVec_eq_of_isTight h.tight h'.tight fun k s => (h.marginals k s).trans (h'.marginals k s).symm

/-- The function U gives a covariance function. -/
def Positive (a b : ℝ) (U : ℝ → ℝ) : Prop := ∀ k (s : Fin k → Icc a b) (x : Fin k → ℝ), 0 ≤ ∑ i, ∑ j, x i*U (min (s i : ℝ) (s j))*x j

theorem quadratic_eq_sum {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) : x ⬝ᵥ S.mulVec x =
    ∑ i, ∑ j, x i*S i j*x j := by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]

theorem posSemidef_semidefinite {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hs : ∀ i j, S i j = S j i)
    (h : ∀ x : Fin k → ℝ, 0 ≤ ∑ i, ∑ j, x i*S i j*x j) : S.PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.ext fun i j => hs j i,fun x => (h x).trans_eq (quadratic_eq_sum S x).symm⟩

section Time
variable [Nonempty (Icc a b)] (U : ℝ → ℝ) {k : ℕ} (c : Fin k → Icc a b ⊕ ι)

/-- The times of the coordinates. A coordinate of the parameter gets an arbitrary time. -/
def timeOf (p : Icc a b ⊕ ι) : Icc a b := Sum.elim id (fun _ => Classical.arbitrary _) p

/-- The indicator of the coordinates of the process. -/
def isTime (p : Icc a b ⊕ ι) : ℝ := Sum.elim (fun _ => 1) (fun _ => 0) p

theorem timePart_eq (p p' : Icc a b ⊕ ι) : timePart U p p' = isTime p*U (min (timeOf p : ℝ) (timeOf p'))*isTime p' := by
  rcases p with s | i <;> rcases p' with t | j <;> simp [timePart,isTime,timeOf]

theorem timePart_sum (x : Fin k → ℝ) : ∑ i, ∑ j, x i*timePart U (c i) (c j)*x j = ∑ i, ∑ j, (x i*isTime (c i))*U (min (timeOf (c i) : ℝ) (timeOf (c j)))*(x j*isTime (c j)) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [timePart_eq]
  ring

end Time

variable [FiniteDimensional ℝ E]

/-- The part of the covariances that comes from the local parameter. -/
theorem gram_eq {I : E →L[ℝ] E} {T : E ≃L[ℝ] E} (h : Root I T) (hi : Function.Injective I)
    {A : E → E} (hA : ∀ y, I (A y) = y) {k : ℕ} (u : Fin k → E) (x : Fin k → ℝ) :
    ∑ i, ∑ j, x i*inner ℝ (u i) (A (u j))*x j = ‖ContinuousLinearMap.adjoint (T : E →L[ℝ] E) (∑ i, x i • u i)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,map_sum,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,h.covariance_eq hi hA]
  ring

theorem posSemidef_covariance [Nonempty (Icc a b)] {U : ℝ → ℝ} (hU : Positive a b U) {I : E →L[ℝ] E}
    {T : E ≃L[ℝ] E} (h : Root I T) (hi : Function.Injective I) {A : E → E} (hA : ∀ y, I (A y) = y)
      (e : ℝ → E) (w : ι → E) {k : ℕ} (c : Fin k → Icc a b ⊕ ι) :
    (Matrix.of fun i j => covariance U e A w (c i) (c j)).PosSemidef := by
  refine posSemidef_semidefinite (fun i j => ?_) fun x => ?_
  · change timePart U (c i) (c j)+inner ℝ (direction e w (c i)) (A (direction e w (c j))) =
      timePart U (c j) (c i)+inner ℝ (direction e w (c j)) (A (direction e w (c i)))
    rw [timePart_eq,timePart_eq,min_comm (timeOf (c i) : ℝ),← h.covariance_eq hi hA,
        ← h.covariance_eq hi hA,real_inner_comm]
    ring
  · have e₁ : ∑ i, ∑ j, x i*(Matrix.of fun i j => covariance U e A w (c i) (c j)) i j*x j = ∑ i, ∑ j, x i*timePart U (c i) (c j)*x j+∑ i, ∑ j, x i*inner ℝ (direction e w (c i)) (A (direction e w (c j)))*x j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.of_apply,covariance]
      ring
    rw [e₁,timePart_sum,gram_eq h hi hA (fun i => direction e w (c i))]
    exact add_nonneg (hU k _ _) (sq_nonneg _)

variable [MeasurableSpace E] [BorelSpace E]

/-- The coordinates of the limit as a function of the local parameter and the Brownian part. -/
def pairing [Nonempty (Icc a b)] (e : ℝ → E) (w : ι → E) {k : ℕ} (c : Fin k → Icc a b ⊕ ι) (p : E × LInf (Icc a b)) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j => isTime (c j)*p.2 (timeOf (c j))+inner ℝ p.1 (direction e w (c j))

omit [FiniteDimensional ℝ E] in
theorem measurable_pairing [SecondCountableTopology E] [Nonempty (Icc a b)] (e : ℝ → E) (w : ι → E) {k : ℕ} (c : Fin k → Icc a b ⊕ ι) : Measurable (pairing e w c) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun j => ?_)
  have h₁ : Measurable fun z : LInf (Icc a b) => z (timeOf (c j)) := (LipschitzWith.of_dist_le_mul (K := 1) fun z z' => by rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm]; exact abs_apply_sub_le z z' _).continuous.measurable
  have h₂ : Measurable fun h : E => (inner ℝ h (direction e w (c j)) : ℝ) := (continuous_id.inner continuous_const).measurable
  exact ((h₁.comp measurable_snd).const_mul _).add (h₂.comp measurable_fst)

/-- The mixture of the shifted Brownian laws is Gaussian. -/
theorem map_pairing_eq_multivariateGaussian_zero [Nonempty (Icc a b)] {U : ℝ → ℝ}
    (hU : Positive a b U) {L : Measure (LInf (Icc a b))} (hL : HazardLimit.IsLimit U a b L)
      {I : E →L[ℝ] E} {T : E ≃L[ℝ] E} (h : Root I T) (hi : Function.Injective I) {A : E → E}
        (hA : ∀ y, I (A y) = y) (e : ℝ → E) (w : ι → E) {k : ℕ} (c : Fin k → Icc a b ⊕ ι) :
    (((stdGaussian E).map T).prod L).map (pairing e w c) = multivariateGaussian 0 (Matrix.of fun i j => covariance U e A w (c i) (c j)) := by
  have := hL.probability
  have hT : Measurable T := T.continuous.measurable
  have : IsProbabilityMeasure ((stdGaussian E).map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hm := measurable_pairing (a := a) (b := b) e w c
  have : IsProbabilityMeasure ((((stdGaussian E).map T).prod L).map (pairing e w c)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_multivariateGaussian (posSemidef_covariance hU h hi hA e w c),inner_zero_right,
      Complex.ofReal_zero,zero_mul,zero_sub]
  have m₀ (y : EuclideanSpace ℝ (Fin k)) : Measurable fun v : EuclideanSpace ℝ (Fin k) => Complex.exp ((inner ℝ v y : ℝ)*Complex.I) := by fun_prop
  have m₁ := m₀ x
  rw [charFun_apply,integral_map hm.aemeasurable m₁.aestronglyMeasurable]
  let x' : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j => x j*isTime (c j)
  let u : E := ∑ j, x j • direction e w (c j)
  have e₁ (p : E × LInf (Icc a b)) : Complex.exp ((inner ℝ (pairing e w c p) x : ℝ)*Complex.I) = Complex.exp ((inner ℝ p.1 u : ℝ)*Complex.I)*Complex.exp ((inner ℝ (coordVec (fun j => timeOf (c j)) p.2) x' : ℝ)*Complex.I) := by
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    congr 3
    rw [PiLp.inner_apply,PiLp.inner_apply,inner_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right]
    change x j*(isTime (c j)*p.2 (timeOf (c j))+inner ℝ p.1 (direction e w (c j))) = x j*inner ℝ p.1 (direction e w (c j))+x j*isTime (c j)*p.2 (timeOf (c j))
    ring
  simp only [e₁]
  rw [integral_prod_mul (fun h : E => Complex.exp ((inner ℝ h u : ℝ)*Complex.I)) (fun z : LInf (Icc a b) => Complex.exp ((inner ℝ (coordVec (fun j => timeOf (c j)) z) x' : ℝ)*Complex.I))]
  have h₁ : ∫ h, Complex.exp ((inner ℝ h u : ℝ)*Complex.I) ∂(stdGaussian E).map T = Complex.exp (-(‖ContinuousLinearMap.adjoint (T : E →L[ℝ] E) u‖^2/2 : ℝ)) := by
    have m₂ : Measurable fun h : E => Complex.exp ((inner ℝ h u : ℝ)*Complex.I) := by fun_prop
    rw [integral_map hT.aemeasurable m₂.aestronglyMeasurable]
    have h₂ := charFun_stdGaussian (ContinuousLinearMap.adjoint (T : E →L[ℝ] E) u)
    rw [charFun_apply] at h₂
    have e₂ (y : E) : (inner ℝ (T y) u : ℝ) = inner ℝ y (ContinuousLinearMap.adjoint (T : E →L[ℝ] E) u) := (ContinuousLinearMap.adjoint_inner_right (T : E →L[ℝ] E) y u).symm
    simp only [e₂]
    rw [h₂]
    congr 1
    push_cast
    ring
  have h₃ : ∫ z, Complex.exp ((inner ℝ (coordVec (fun j => timeOf (c j)) z) x' : ℝ)*Complex.I) ∂L = Complex.exp (-((∑ i, ∑ j, x' i*U (min (timeOf (c i) : ℝ) (timeOf (c j)))*x' j)/2 : ℝ)) := by
    have h₄ := hL.marginals k fun j => timeOf (c j)
    have hS : (Matrix.of fun i j => U (min (timeOf (c i) : ℝ) (timeOf (c j)))).PosSemidef :=
        posSemidef_semidefinite (fun i j => by rw [Matrix.of_apply,Matrix.of_apply,min_comm]) fun y
          => hU k (fun j => timeOf (c j)) y
    have h₅ := charFun_multivariateGaussian (μ := 0) hS x'
    rw [← h₄,charFun_apply,
        integral_map (continuous_coordVec _).measurable.aemeasurable
          (m₀ x').aestronglyMeasurable,inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub,quadratic_eq_sum] at h₅
    rw [h₅]
    push_cast
    simp only [Matrix.of_apply]
  have m₃ : ∑ i, ∑ j, x i*(Matrix.of fun i j => covariance U e A w (c i) (c j)) i j*x j = (∑ i, ∑ j, x' i*U (min (timeOf (c i) : ℝ) (timeOf (c j)))*x' j)+‖ContinuousLinearMap.adjoint (T : E →L[ℝ] E) u‖^2 := by
    rw [← gram_eq h hi hA (fun i => direction e w (c i)),
        show (∑ i, ∑ j, x' i*U (min (timeOf (c i) : ℝ) (timeOf (c j)))*x' j) =
          _ from (timePart_sum U c x).symm,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply,covariance]
    ring
  rw [h₁,h₃,← Complex.exp_add,quadratic_eq_sum,m₃]
  congr 1
  push_cast
  ring

/-- The averages of the limit in the general theorem on joint limits. -/
theorem integral_multivariateGaussian_zero_eq [Nonempty (Icc a b)] {U : ℝ → ℝ} (hU : Positive a b U)
    {L : Measure (LInf (Icc a b))} (hL : HazardLimit.IsLimit U a b L) {I : E →L[ℝ] E}
      {T : E ≃L[ℝ] E} (h : Root I T) (hi : Function.Injective I) {A : E → E} (hA : ∀ y, I (A y) = y)
        {e : ℝ → E} {w : ι → E} [Fintype ι]
    {D : E → LInf (Icc a b)} (hD : ∀ v t, D v t = inner ℝ v (e t)) {k : ℕ} (c : Fin k → Icc a b ⊕ ι) (g : EuclideanSpace ℝ (Fin k) →ᵇ ℝ) :
    ∫ v, g v ∂multivariateGaussian 0 (Matrix.of fun i j => covariance U e A w (c i) (c j)) = ∫ v, ∫ z, g (coordVec c (sumLInf (z,coordinates w v))) ∂L.map (fun z => z-D v) ∂(stdGaussian E).map T := by
  have := hL.probability
  have : IsProbabilityMeasure ((stdGaussian E).map T) := (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).mpr inferInstance
  have hm := measurable_pairing (a := a) (b := b) e w c
  have m₁ : Measurable fun p : E × LInf (Icc a b) => g (pairing e w c p) := g.continuous.measurable.comp hm
  rw [← map_pairing_eq_multivariateGaussian_zero hU hL h hi hA e w c,
      integral_map hm.aemeasurable g.continuous.measurable.aestronglyMeasurable,integral_prod _
        (Integrable.of_bound m₁.aestronglyMeasurable ‖g‖
          (ae_of_all _ fun p => g.norm_coe_le_norm _))]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have c₁ : Continuous fun z : LInf (Icc a b) => z-D v := continuous_id.sub continuous_const
  have c₂ : Continuous fun z : LInf (Icc a b) => g (coordVec c (sumLInf (z,coordinates w v))) := g.continuous.comp ((continuous_coordVec c).comp (continuous_sumLInf.comp (continuous_id.prodMk continuous_const)))
  change ∫ z, g (pairing e w c (v,z)) ∂L = ∫ z, g (coordVec c (sumLInf (z,coordinates w v))) ∂L.map (fun z => z-D v)
  rw [integral_map c₁.measurable.aemeasurable c₂.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => congrArg g (congrArg (WithLp.toLp 2) (funext fun j => ?_)))
  cases hc : c j with
  | inl t =>
    change (1 : ℝ)*z t+inner ℝ v (-e t) = z t-D v t
    rw [hD,inner_neg_right]
    ring
  | inr i =>
    change (0 : ℝ)*z _+inner ℝ v (w i) = coordinates w v i
    rw [coordinates_apply,zero_mul,zero_add,real_inner_comm]

end NonparametricBayes.CoxMixture
end
