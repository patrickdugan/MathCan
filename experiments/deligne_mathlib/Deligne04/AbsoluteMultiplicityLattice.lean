import Mathlib.Tactic

/-! ABS-02: scaled radical lattice and its metric. All statements are
elementary algebraic lemmas; no arithmetic abc or absolute shtuka is assumed. -/
namespace MathCan.AbsoluteMultiplicityLattice

def q (u v : ℤ) : ℤ := u^2 + v^2 + (u-v)^2
def bilinear (u v w z : ℤ) : ℤ := 2*u*w + 2*v*z - u*z - v*w

theorem gram_determinant (u v w z : ℤ) :
    q u v * q w z - bilinear u v w z ^ 2 = 3 * (u*z-v*w)^2 := by
  unfold q bilinear
  ring

theorem image_membership (r s t a b c : ℤ) :
    t ∣ s*t*a-r*t*b ∧ s ∣ s*t*a-r*s*c ∧
    r ∣ (s*t*a-r*t*b)-(s*t*a-r*s*c) := by
  refine ⟨⟨s*a-r*b, ?_⟩, ⟨t*a-r*c, ?_⟩, ⟨s*c-t*b, ?_⟩⟩ <;> ring

theorem basis_det (r s t k : ℤ) :
    t*(s*r)-(s*k)*0 = r*s*t := by ring

/-- Any vector meeting the three congruences is in the proposed basis,
given a Bezout certificate for s mod r and a certificate for k. -/
theorem basis_complete (r s t k i j d h l m : ℤ)
    (hd : t*i-s*j = r*d) (hk : s*k-t = r*h)
    (hinv : s*l = 1+r*m) :
    ∃ n : ℤ, s*j = i*(s*k) + n*(s*r) := by
  have hsj : s*(j-k*i) = -r*(d+h*i) := by
    calc
      s*(j-k*i) = -(t*i-s*j)-(s*k-t)*i := by ring
      _ = -(r*d)-(r*h)*i := by rw [hd, hk]
      _ = -r*(d+h*i) := by ring
  let n := -l*(d+h*i)-m*(j-k*i)
  have hcoord : j-k*i = r*n := by
    calc
      j-k*i = (s*l-r*m)*(j-k*i) := by rw [hinv]; ring
      _ = l*(s*(j-k*i))-r*m*(j-k*i) := by ring
      _ = r*n := by rw [hsj]; dsimp [n]; ring
  refine ⟨n, ?_⟩
  calc
    s*j = i*(s*k)+s*(j-k*i) := by ring
    _ = i*(s*k)+n*(s*r) := by rw [hcoord]; ring

/-- Algebraic certificate for the rank-two Hermite bound from the Gram
identity and the Gauss reduction inequalities. -/
theorem reduced_hermite_bound (a b e d : ℤ)
    (ha : 0 < a) (hd : 0 < d) (hab : a ≤ b)
    (he : 4*e^2 ≤ a^2) (hdet : a*b-e^2 = 3*d^2) :
    a ≤ 2*d := by
  have hprod : 0 ≤ a*(b-a) := mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hab)
  have hsq : a^2 ≤ 4*d^2 := by nlinarith [hprod, he, hdet]
  by_contra! h
  have hp : 0 < (a-2*d)*(a+2*d) :=
    mul_pos (sub_pos.mpr h) (by omega)
  nlinarith [hp, hsq]

#print axioms gram_determinant
#print axioms image_membership
#print axioms basis_det
#print axioms basis_complete
#print axioms reduced_hermite_bound

end MathCan.AbsoluteMultiplicityLattice
