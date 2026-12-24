import Mathlib.Tactic

/-! ABS-09: integer quotient norm and modular evaluation certificates.
The full homogeneous polynomial and jet interpolation proofs are in the report. -/
namespace MathCan.AbsoluteMultiplicityQuotient

theorem rounding_identity (k q r x y : ℤ) :
    k*(x^2+y^2+(k-r)*q^2+r*(q+1)^2) -
      (k*(x^2+y^2)+(k*q+r)^2) = r*(k-r) := by
  ring

theorem rounding_bound (k r : ℤ) (hr : 0 ≤ r) (hk : r ≤ k) :
    0 ≤ r*(k-r) ∧ 4*r*(k-r) ≤ k^2 := by
  constructor
  · exact mul_nonneg hr (sub_nonneg.mpr hk)
  · nlinarith only [sq_nonneg (k-2*r)]

/-- A supporting affine lower bound on integer squares at q and q+1. -/
theorem integer_square_lower (x q : ℤ) :
    (2*q+1)*x-q*(q+1) ≤ x^2 := by
  by_cases h : x ≤ q
  · have h' : 0 ≤ (q-x)*(q+1-x) := mul_nonneg (by omega) (by omega)
    nlinarith only [h']
  · have h' : 0 ≤ (x-q)*(x-q-1) := mul_nonneg (by omega) (by omega)
    nlinarith only [h']

theorem list_balanced_lower (xs : List ℤ) (q : ℤ) :
    (2*q+1)*xs.sum-(xs.length : ℤ)*q*(q+1) ≤
      (xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    have h := integer_square_lower x q
    nlinarith only [h, ih]

theorem integral_minimum_lower (xs : List ℤ) (q r k : ℤ)
    (hk : (xs.length : ℤ) = k) (hs : xs.sum = k*q+r) :
    (k-r)*q^2+r*(q+1)^2 ≤ (xs.map (fun x => x^2)).sum := by
  have h := list_balanced_lower xs q
  rw [hk,hs] at h
  have he : (2*q+1)*(k*q+r)-k*q*(q+1) =
      (k-r)*q^2+r*(q+1)^2 := by ring
  rw [he] at h
  exact h

/-- Evaluation differences in the kernel generate precisely the claimed
principal ideal once a Bezout certificate for the residual monomials is supplied. -/
theorem kernel_image_exact (N u v x y T : ℤ) (h : x*u+y*v=1) :
    N ∣ T ↔ ∃ s t : ℤ, T=s*(N*u)+t*(N*v) := by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k*x,k*y,?_⟩
    calc
      T=N*k := hk
      _=N*k*(x*u+y*v) := by rw [h]; ring
      _=(k*x)*(N*u)+(k*y)*(N*v) := by ring
  · rintro ⟨s,t,ht⟩
    refine ⟨s*u+t*v,?_⟩
    rw [ht]
    ring

theorem unit_residue_cancel (m v inv t q r : ℤ)
    (h : inv*v=1+m*q) (he : v*t=m*r) :
    m ∣ t := by
  refine ⟨inv*r-q*t,?_⟩
  calc
    t=(inv*v-m*q)*t := by rw [h]; ring
    _=inv*(v*t)-m*q*t := by ring
    _=m*(inv*r-q*t) := by rw [he]; ring

/-- One step of charging an extra jet congruence to an index. -/
theorem index_charge (m extra : ℤ) : m ∣ m*extra := ⟨extra,rfl⟩

#print axioms rounding_identity
#print axioms rounding_bound
#print axioms integer_square_lower
#print axioms list_balanced_lower
#print axioms integral_minimum_lower
#print axioms kernel_image_exact
#print axioms unit_residue_cancel
#print axioms index_charge

end MathCan.AbsoluteMultiplicityQuotient
