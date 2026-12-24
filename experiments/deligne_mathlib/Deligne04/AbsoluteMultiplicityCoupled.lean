import Mathlib.Tactic

/-! ABS-10: supporting certificates for coupled boundary jets.
Full polynomial interpolation, covolume and asymptotic estimates are in
the research note; these are algebraic and arithmetic support lemmas. -/
namespace MathCan.AbsoluteMultiplicityCoupled

/-- A unit coefficient permits one coupled congruence to replace two
independent coordinatewise congruences. -/
theorem coupled_local_iff (m u v x y i j : ℤ)
    (hinv : i*u = 1+m*j) :
    m ∣ u*x+v*y ↔ m ∣ x+i*v*y := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨i*k-j*x,?_⟩
    calc
      x+i*v*y = i*(u*x+v*y)-m*j*x := by
        linear_combination -x*hinv
      _ = m*(i*k-j*x) := by rw [hk]; ring
  · rintro ⟨k,hk⟩
    refine ⟨u*k-j*v*y,?_⟩
    calc
      u*x+v*y = u*(x+i*v*y)-m*j*v*y := by
        linear_combination -v*y*hinv
      _ = m*(u*k-j*v*y) := by rw [hk]; ring

/-- The h=2, a=1, b=7, c=8 block admits jet (8,1)
under the coupled congruence, but violates both diagonal conditions. -/
theorem strict_local_example :
    (16:ℤ) ∣ (8+8*1) ∧ ¬ (16:ℤ) ∣ 8 ∧ ¬ (2:ℤ) ∣ 1 := by
  norm_num

theorem nonzero_multiple_square (m k t : ℤ)
    (hk : k ≠ 0) (ht : t=m*k) : m^2 ≤ t^2 := by
  have hk2 : 1 ≤ k^2 := by
    by_cases hp : 0 < k
    · have h : 0 ≤ (k-1)*(k+1) := mul_nonneg (by omega) (by omega)
      nlinarith
    · have h : 0 ≤ (-k-1)*(-k+1) := mul_nonneg (by omega) (by omega)
      nlinarith
  rw [ht,mul_pow]
  calc
    m^2=m^2*1 := by ring
    _ ≤ m^2*k^2 := mul_le_mul_of_nonneg_left hk2 (sq_nonneg _)

theorem two_shift_loss (a b x y : ℚ) :
    a*(x^2+y^2)+2*b*x*y =
      (a-b)*(x^2+y^2)+b*(x+y)^2 := by ring

theorem two_shift_lower (a b x y : ℚ) (hb : 0 ≤ b) :
    (a-b)*(x^2+y^2) ≤ a*(x^2+y^2)+2*b*x*y := by
  rw [two_shift_loss]
  have h : 0 ≤ b*(x+y)^2 := mul_nonneg hb (sq_nonneg _)
  linarith

/-- Rational square loss for a single shift after solving the real
normal equation a*z=-u. -/
theorem projection_identity (a u z k base : ℚ) (h : a*z = -u) :
    base+2*u*k+a*k^2 = (base+u*z)+a*(k-z)^2 := by
  calc
    base+2*u*k+a*k^2 =
      base+u*z+a*(k-z)^2+(2*k-z)*(u+a*z) := by ring
    _ = (base+u*z)+a*(k-z)^2 := by rw [h]; ring

#print axioms coupled_local_iff
#print axioms strict_local_example
#print axioms nonzero_multiple_square
#print axioms two_shift_loss
#print axioms two_shift_lower
#print axioms projection_identity

end MathCan.AbsoluteMultiplicityCoupled
