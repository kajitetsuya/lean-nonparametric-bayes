/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
module
public import NonparametricBayes.Coverage.ScoreUpper
public import NonparametricBayes.Coverage.ScoreDerivative

/-! # Differentiating the normalized random-score coefficients
Szabó, van der Vaart, and van Zanten, arXiv:1310.4489v5, proof of Theorem 3.6, pp. 19–26, and the Appendix proof of (5.4), (A.1)–(A.3), pp. 35–37. Normalize by effective dimension before taking any supremum over the search interval.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Classical
namespace NonparametricBayes.AdaptiveCredibleBall

open HeavyTailedSeries
open scoped Topology
variable {k : Seq} {n a p : ℝ}

def unitWeight (k : Seq) (n p a : ℝ) (i : ℕ) := logWidth k n a i / effective a p n

def velocity (k : Seq) (n p a : ℝ) (i : ℕ) :=
  -2*log (freq i)*(1-2*shrink (odds k n a i)) + 2*log n/(degree a p)^2

def speed (k : Seq) (n p a : ℝ) (i : ℕ) :=
  velocity k n p a i * unitWeight k n p a i

theorem hasDerivAt_effective (hn : 0 < n) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    HasDerivAt (fun t => effective t p n)
      (-(2*log n/(degree a p)^2)*effective a p n) a := by
  have he : 0 < degree a p := zero_lt_one.trans_le (one_le_degree ha hp)
  have hd : HasDerivAt (fun t => degree t p) 2 a := by
    simpa [degree] using! ((((hasDerivAt_id' a).const_mul 2).add_const (2*p)).add_const 1)
  have hx := HasDerivAt.const_rpow hn ((hasDerivAt_const a (1:ℝ)).div hd he.ne')
  change HasDerivAt (fun x => n^(1/degree x p)) (_ * n^(1/degree a p)) a
  convert! hx using 1
  simp only [Pi.div_apply]
  ring

theorem hasDerivAt_logWidth (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (a : ℝ) (i : ℕ) :
    HasDerivAt (fun t => logWidth k n t i)
      (-2*log (freq i)*(1-2*shrink (odds k n a i))*logWidth k n a i) a := by
  have hu := hasDerivAt_shrink hk hn a i
  convert! ((hu.mul (hu.const_sub 1)).const_mul (log (freq i))) using 1
  unfold logWidth width
  ring

theorem hasDerivAt_unitWeight (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (ha : 0 ≤ a) (hp : 0 ≤ p) (i : ℕ) :
    HasDerivAt (fun t => unitWeight k n p t i) (speed k n p a i) a := by
  have he : 0 < effective a p n := by unfold effective;positivity
  have hd := zero_lt_one.trans_le (one_le_degree ha hp)
  convert! (hasDerivAt_logWidth hk hn a i).div (hasDerivAt_effective hn ha hp) he.ne' using 1
  unfold speed velocity unitWeight
  field_simp
  ring

theorem continuousAt_speed (hk : ∀ i, k i ≠ 0) (hn : 0 < n) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (i : ℕ) : ContinuousAt (fun t => speed k n p t i) a := by
  have hu := (hasDerivAt_unitWeight hk hn ha hp i).continuousAt
  have hx := (hasDerivAt_shrink hk hn a i).continuousAt
  have hd := zero_lt_one.trans_le (one_le_degree ha hp)
  have hg : Continuous (fun t => degree t p) := by unfold degree;fun_prop
  unfold speed velocity
  exact ((continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul hx))).add
    (continuousAt_const.div (hg.continuousAt.pow 2) (show degree a p^2 ≠ 0 from (sq_pos_of_pos hd).ne'))).mul hu

end NonparametricBayes.AdaptiveCredibleBall
