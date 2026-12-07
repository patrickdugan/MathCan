import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CertDyn02

noncomputable section

def energy (s x y : ℝ) : ℝ := (x+s*y)^2+y^2

/-- The shear metric is positive on every nonzero state. -/
theorem energyPositive (s x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < energy s x y := by
  unfold energy
  by_cases hy : y = 0
  · have hx : x ≠ 0 := h.resolve_right (fun hn => hn hy)
    simpa [hy] using sq_pos_of_ne_zero hx
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)

/-- Integer-numerator form of S^-1 R S. This is exact for all shear
parameters and real states. Divide by d² to obtain the normalized map. -/
theorem shearRotationEnergy (s u v x y : ℝ) :
    energy s ((u+s*v)*x+(v+s^2*v)*y) (-v*x+(u-s*v)*y)
      = (u^2+v^2)*energy s x y := by
  unfold energy
  ring

/-- A two-dimensional positive semidefinite certificate with positive
first pivot and nonnegative determinant. -/
theorem psd2 (a b c x y : ℝ) (ha : 0 < a) (hd : 0 ≤ a*c-b^2) :
    0 ≤ a*x^2+2*b*x*y+c*y^2 := by
  have hid : a*(a*x^2+2*b*x*y+c*y^2) =
      (a*x+b*y)^2+(a*c-b^2)*y^2 := by ring
  have hp : 0 ≤ a*(a*x^2+2*b*x*y+c*y^2) := by
    rw [hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _))
  by_contra! hn
  have hneg := mul_neg_of_pos_of_neg ha hn
  linarith only [hp,hneg]

/-- Degenerate first pivot of a PSD witness: its off-diagonal must vanish. -/
theorem psd2ZeroPivot (b c x y : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ -b^2) :
    0 ≤ 2*b*x*y+c*y^2 := by
  have hb : b = 0 := by
    by_contra hn
    have hpos := sq_pos_of_ne_zero hn
    linarith only [hd,hpos]
  simpa [hb] using mul_nonneg hc (sq_nonneg y)

def step (z : ℝ × ℝ) : ℝ × ℝ :=
  ((6*z.1+6*z.2)/5, -3*z.1/5)

theorem exampleEnergy (z : ℝ × ℝ) :
    energy 1 (step z).1 (step z).2 =
      (18/25:ℝ)*energy 1 z.1 z.2 := by
  unfold step energy
  ring

def orbit : ℕ → (ℝ × ℝ) → (ℝ × ℝ)
  | 0, z => z
  | n+1, z => step (orbit n z)

/-- Energy equality at every recurrent visit for the exhibited map. -/
theorem orbitEnergy (n : ℕ) (z : ℝ × ℝ) :
    energy 1 (orbit n z).1 (orbit n z).2 =
      (18/25:ℝ)^n*energy 1 z.1 z.2 := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    change energy 1 (step (orbit n z)).1 (step (orbit n z)).2 = _
    rw [exampleEnergy, ih, pow_succ]
    ring

/-- Scalar radius arithmetic after the norm triangle and linear
contraction bounds have been established. -/
theorem disturbedRadius (q R r e : ℝ) (hq : 0 ≤ q) (hr : r ≤ R)
    (he : e ≤ (1-q)*R) : q*r+e ≤ R := by
  have h := mul_le_mul_of_nonneg_left hr hq
  nlinarith only [he,h]

end

end CertDyn02

#print axioms CertDyn02.energyPositive
#print axioms CertDyn02.shearRotationEnergy
#print axioms CertDyn02.psd2
#print axioms CertDyn02.psd2ZeroPivot
#print axioms CertDyn02.exampleEnergy
#print axioms CertDyn02.orbitEnergy
#print axioms CertDyn02.disturbedRadius
