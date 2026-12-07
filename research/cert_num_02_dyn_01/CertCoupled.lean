import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CertDyn04

/-- Given nonnegative component gains and a strict diagonal slack, the
product condition constructs a positive weighted max-norm witness. -/
theorem gainWitness (a b c d q : ℝ) (hb : 0 < b) (ha : a < q)
    (hprod : b*c ≤ (q-a)*(q-d)) :
    0 < b ∧ 0 < q-a ∧
    a*b+b*(q-a) ≤ q*b ∧ c*b+d*(q-a) ≤ q*(q-a) := by
  refine ⟨hb,sub_pos.mpr ha,?_,?_⟩
  · have h : a*b+b*(q-a) = q*b := by ring
    exact le_of_eq h
  · nlinarith only [hprod]

/-- If reverse feedback exceeds the product of diagonal slacks, no
positive weighted row-sum witness at contraction factor one exists. -/
theorem feedbackObstruction (a b c d w v : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : 0 < w) (hv : 0 < v)
    (hbad : (1-a)*(1-d) < b*c)
    (h1 : a*w+b*v ≤ w) (h2 : c*w+d*v ≤ v) : False := by
  have hA : b*v ≤ (1-a)*w := by nlinarith only [h1]
  have hB : c*w ≤ (1-d)*v := by nlinarith only [h2]
  have hmul := mul_le_mul hA hB (mul_nonneg hc (le_of_lt hw))
    ((mul_nonneg hb (le_of_lt hv)).trans hA)
  have hprod : (b*c)*(w*v) ≤ ((1-a)*(1-d))*(w*v) := by
    calc
      _ = (b*v)*(c*w) := by ring
      _ ≤ ((1-a)*w)*((1-d)*v) := hmul
      _ = _ := by ring
  exact (not_lt_of_ge hprod) (mul_lt_mul_of_pos_right hbad (mul_pos hw hv))

/-- Propagate a coupled error tube with nonnegative gains and component
residuals. The hypotheses must be valid uniformly on the declared region. -/
theorem weightedTubeStep (a b c d w v q ε r x y X Y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r)
    (hx : x ≤ w*r) (hy : y ≤ v*r)
    (hrow1 : a*w+b*v ≤ q*w) (hrow2 : c*w+d*v ≤ q*v)
    (hX : X ≤ a*x+b*y+w*ε) (hY : Y ≤ c*x+d*y+v*ε) :
    X ≤ w*(q*r+ε) ∧ Y ≤ v*(q*r+ε) := by
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  have hcx := mul_le_mul_of_nonneg_left hx hc
  have hdy := mul_le_mul_of_nonneg_left hy hd
  constructor
  · calc
      X ≤ a*x+b*y+w*ε := hX
      _ ≤ a*(w*r)+b*(v*r)+w*ε := add_le_add (add_le_add hax hby) (le_refl _)
      _ = (a*w+b*v)*r+w*ε := by ring
      _ ≤ (q*w)*r+w*ε := add_le_add (mul_le_mul_of_nonneg_right hrow1 hr) (le_refl _)
      _ = _ := by ring
  · calc
      Y ≤ c*x+d*y+v*ε := hY
      _ ≤ c*(w*r)+d*(v*r)+v*ε := add_le_add (add_le_add hcx hdy) (le_refl _)
      _ = (c*w+d*v)*r+v*ε := by ring
      _ ≤ (q*v)*r+v*ε := add_le_add (mul_le_mul_of_nonneg_right hrow2 hr) (le_refl _)
      _ = _ := by ring

/-- Conditional all-visit invariance of a coupled two-component tube.
No assumption that the projected component evolves autonomously. -/
theorem tubeOrbit (x y : ℕ → ℝ) (a b c d w v q ε R : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hR : 0 ≤ R)
    (hrow1 : a*w+b*v ≤ q*w) (hrow2 : c*w+d*v ≤ q*v)
    (hbudget : q*R+ε ≤ R)
    (hx : x 0 ≤ w*R) (hy : y 0 ≤ v*R)
    (hstep : ∀ n, x n ≤ w*R → y n ≤ v*R →
       x (n+1) ≤ a*x n+b*y n+w*ε ∧
       y (n+1) ≤ c*x n+d*y n+v*ε)
    (n : ℕ) : x n ≤ w*R ∧ y n ≤ v*R := by
  induction n with
  | zero => exact ⟨hx,hy⟩
  | succ n ih =>
    have h := hstep n ih.1 ih.2
    have bound := weightedTubeStep a b c d w v q ε R (x n) (y n)
      (x (n+1)) (y (n+1)) ha hb hc hd hR ih.1 ih.2 hrow1 hrow2 h.1 h.2
    exact ⟨bound.1.trans (mul_le_mul_of_nonneg_left hbudget hw),
      bound.2.trans (mul_le_mul_of_nonneg_left hbudget hv)⟩

/-- Two-sided readout control from both state components. -/
theorem protectedReadout (x y a b R S bias m : ℝ)
    (hx : |x| ≤ R) (hy : |y| ≤ S)
    (hmargin : m ≤ bias - |a| * R - |b| * S) :
    m ≤ bias+a*x+b*y := by
  have hax : |a*x| ≤ |a| * R := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg a)
  have hby : |b*y| ≤ |b| * S := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg b)
  have hlx := neg_abs_le (a*x)
  have hly := neg_abs_le (b*y)
  linarith only [hax,hby,hlx,hly,hmargin]

end CertDyn04

#print axioms CertDyn04.gainWitness
#print axioms CertDyn04.feedbackObstruction
#print axioms CertDyn04.weightedTubeStep
#print axioms CertDyn04.tubeOrbit
#print axioms CertDyn04.protectedReadout
