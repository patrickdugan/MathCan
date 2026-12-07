import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace CertDyn16

/-- Exact score increment splits into a linear and a bilinear term. -/
theorem scoreIncrement (q k dq dk : ℝ) :
    (q+dq)*(k+dk)-q*k = dq*k+q*dk+dq*dk := by ring

/-- A normalized weighted sum of centered values is zero. -/
theorem centeredMass {ι : Type*} (s : Finset ι) (p v : ι → ℝ) (m : ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hm : m = ∑ i ∈ s, p i*v i) :
    ∑ i ∈ s, p i*(v i-m) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
  linarith only [hm]

/-- The range variance identity yields Popoviciu's bound once the
pointwise endpoint product has been averaged. -/
theorem varianceRange (l u m second : ℝ)
    (h : second ≤ (l+u)*m-l*u) :
    4*(second-m^2) ≤ (u-l)^2 := by
  nlinarith only [h, sq_nonneg (2*m-l-u)]

/-- The covariance and centered third-moment bounds combine into the
absolute second-derivative budget. Analytic moment bounds are premises. -/
theorem curvatureBudget (cov third a b c : ℝ)
    (hc : |cov| ≤ a*b/4) (ht : |third| ≤ c*b^2/4) :
    |2*cov+third| ≤ a*b/2+c*b^2/4 := by
  have h := abs_add_le (2*cov) third
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at h
  linarith only [h,hc,ht]

/-- An improved lower bound on the same linear objective can replace the
previous bound without losing a separately certified offset increment. -/
theorem replaceLinearLower (constant linear error oldLinear newLinear delta old : ℝ)
    (h : old = constant+oldLinear+error+delta)
    (hl : newLinear ≤ linear) (hd : oldLinear ≤ newLinear) :
    old+(newLinear-oldLinear) ≤ constant+linear+error+delta := by
  linarith only [h,hl]

end CertDyn16

#print axioms CertDyn16.scoreIncrement
#print axioms CertDyn16.centeredMass
#print axioms CertDyn16.varianceRange
#print axioms CertDyn16.curvatureBudget
#print axioms CertDyn16.replaceLinearLower
