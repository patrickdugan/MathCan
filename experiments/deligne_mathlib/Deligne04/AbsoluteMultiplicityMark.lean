import Mathlib.Tactic

/-! ABS-03: exact modular certificates for exponent-sensitive marks.
These are integer algebra lemmas, with explicit local unit hypotheses.
They do not establish an arithmetic height inequality. -/
namespace MathCan.AbsoluteMultiplicityMark

theorem cancel_unit (m u v e f k l : ℤ)
    (hunit : u*v = 1+m*k)
    (h : u*(e-f) = m*l) : m ∣ e-f := by
  refine ⟨v*l-k*(e-f), ?_⟩
  calc
    e-f = (u*v-m*k)*(e-f) := by rw [hunit]; ring
    _ = v*(u*(e-f))-m*k*(e-f) := by ring
    _ = m*(v*l-k*(e-f)) := by rw [h]; ring

/-- Unique reconstruction of an exponent within the specified residue range. -/
theorem bounded_exponent_unique (m u v e f k l : ℤ)
    (hm : 0 < m) (he : 0 ≤ e) (he' : e < m)
    (hf : 0 ≤ f) (hf' : f < m)
    (hunit : u*v = 1+m*k)
    (h : u*(e-f) = m*l) : e = f := by
  obtain ⟨q,hq⟩ := cancel_unit m u v e f k l hunit h
  by_cases hz : q = 0
  · simp [hz] at hq
    omega
  · rcases lt_or_gt_of_ne hz with hn | hp
    · have ht : 0 ≤ m*(-q-1) :=
        mul_nonneg (le_of_lt hm) (by omega)
      have hb : m*q ≤ -m := by nlinarith only [ht]
      omega
    · have ht : 0 ≤ m*(q-1) :=
        mul_nonneg (le_of_lt hm) (by omega)
      have hb : m ≤ m*q := by nlinarith only [ht]
      omega

/-- A summand that is a unit modulo p remains a unit after adding
a multiple of p. Applies to the unique isolated prime-power summand
in the numerator of the reciprocal-prime-power mark. -/
theorem isolated_unit (p a b u v w : ℤ)
    (hunit : a*u = 1+p*v) (hsum : b = a+p*w) :
    ∃ t : ℤ, b*u = 1+p*t := by
  refine ⟨v+w*u, ?_⟩
  rw [hsum, add_mul, hunit]
  ring

/-- Unit certificate for the difference of two reduced fractions
with coprime denominators, at the first denominator. -/
theorem difference_unit_left (a b A B x y u v : ℤ)
    (hA : A*x = 1+a*y) (hab : b*u = 1+a*v) :
    ∃ t : ℤ, (A*b-B*a)*(x*u) = 1+a*t := by
  refine ⟨y+v+a*y*v-B*x*u, ?_⟩
  calc
    (A*b-B*a)*(x*u) = (A*x)*(b*u)-a*B*x*u := by ring
    _ = 1+a*(y+v+a*y*v-B*x*u) := by rw [hA, hab]; ring

theorem difference_unit_right (a b A B x y u v : ℤ)
    (hB : B*x = 1+b*y) (hab : a*u = 1+b*v) :
    ∃ t : ℤ, (A*b-B*a)*(-(x*u)) = 1+b*t := by
  refine ⟨y+v+b*y*v-A*x*u, ?_⟩
  calc
    (A*b-B*a)*(-(x*u)) = (B*x)*(a*u)-b*A*x*u := by ring
    _ = 1+b*(y+v+b*y*v-A*x*u) := by rw [hB, hab]; ring

/-- Combine unit certificates at coprime moduli using Bezout data. -/
theorem merge_moduli (N a b x y u v m n : ℤ)
    (hx : N*x = 1+a*u) (hy : N*y = 1+b*v)
    (hab : a*m+b*n = 1) :
    ∃ i j : ℤ, N*i = 1+a*b*j := by
  refine ⟨x*b*n+y*a*m, u*n+v*m, ?_⟩
  calc
    N*(x*b*n+y*a*m) = (N*x)*b*n+(N*y)*a*m := by ring
    _ = (a*m+b*n)+a*b*(u*n+v*m) := by rw [hx,hy]; ring
    _ = 1+a*b*(u*n+v*m) := by rw [hab]

/-- If the reduced denominator products are ab and ac, their gcd
recovers a whenever b and c are coprime. -/
theorem recover_left (a b c : ℕ) (h : Nat.Coprime b c) :
    Nat.gcd (a*b) (a*c) = a := by
  change Nat.gcd b c = 1 at h
  rw [Nat.gcd_mul_left, h, Nat.mul_one]

#print axioms cancel_unit
#print axioms bounded_exponent_unique
#print axioms isolated_unit
#print axioms difference_unit_left
#print axioms difference_unit_right
#print axioms merge_moduli
#print axioms recover_left

end MathCan.AbsoluteMultiplicityMark
