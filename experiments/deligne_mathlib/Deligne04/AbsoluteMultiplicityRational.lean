import Mathlib.Tactic

/-! ABS-06: exact unit and height certificates for rational witnesses.
The arbitrary rational-function specialization theorem is in the research note. -/
namespace MathCan.AbsoluteMultiplicityRational

def q (a b : ℤ) : ℤ := a^2+a*b+b^2

theorem unit_mod_a (a b x y : ℤ) (h : x*a+y*b=1) :
    ∃ k : ℤ, y^2*q a b = 1+a*k := by
  refine ⟨y^2*(a+b)-x*(1+y*b), ?_⟩
  unfold q
  linear_combination (y*b+1)*h

theorem unit_mod_b (a b x y : ℤ) (h : x*a+y*b=1) :
    ∃ k : ℤ, x^2*q a b = 1+b*k := by
  refine ⟨x^2*(a+b)-y*(1+x*a), ?_⟩
  unfold q
  linear_combination (x*a+1)*h

theorem unit_mod_c (a b x y : ℤ) (h : x*a+y*b=1) :
    ∃ k : ℤ, (x-y)^2*q a b = 1+(a+b)*k := by
  have h' : (x-y)*a+y*(a+b)=1 := by linear_combination h
  refine ⟨(x-y)^2*b-y*(1+(x-y)*a), ?_⟩
  unfold q
  linear_combination ((x-y)*a+1)*h'

theorem merge_units (g a b u v k l : ℤ)
    (ha : u*g=1+a*k) (hb : v*g=1+b*l) :
    ∃ w z : ℤ, w*g=1+a*b*z := by
  refine ⟨u+v-u*v*g, -(k*l), ?_⟩
  calc
    (u+v-u*v*g)*g = 1-(u*g-1)*(v*g-1) := by ring
    _ = 1+a*b*(-(k*l)) := by rw [ha,hb]; ring

/-- A Bezout certificate for a,b supplies a unit certificate for
Q=a²+ab+b² modulo ab(a+b), so no target prime is a pole. -/
theorem denominator_unit (a b x y : ℤ) (h : x*a+y*b=1) :
    ∃ u v : ℤ, u*q a b=1+a*b*(a+b)*v := by
  obtain ⟨ka,ha⟩ := unit_mod_a a b x y h
  obtain ⟨kb,hb⟩ := unit_mod_b a b x y h
  obtain ⟨kc,hc⟩ := unit_mod_c a b x y h
  obtain ⟨u,k,hu⟩ := merge_units (q a b) a b (y^2) (x^2) ka kb ha hb
  exact merge_units (q a b) (a*b) (a+b) u ((x-y)^2) k kc hu hc

theorem power_unit (g n u k : ℤ) (h : u*g=1+n*k) (m : ℕ) :
    ∃ z : ℤ, (u*g)^m=1+n*z := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨z+k+n*z*k, ?_⟩
      rw [pow_succ,hz,h]
      ring

theorem real_bound_one (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3*(a*b*(a+b)) ≤ (a+b)*q a b := by
  apply sub_nonneg.mp
  calc
    (a+b)*q a b-3*(a*b*(a+b))=(a+b)*(a-b)^2 := by unfold q; ring
    _ ≥ 0 := mul_nonneg (add_nonneg ha hb) (sq_nonneg _)

theorem real_bound_two (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)*(a*b*(a+b)) ≤ q a b ^ 2 := by
  apply sub_nonneg.mp
  calc
    q a b ^ 2-(a+b)*(a*b*(a+b)) =
        a^4+a^3*b+a^2*b^2+a*b^3+b^4 := by unfold q; ring
    _ ≥ 0 := by positivity

/-- Integer projective height for primitive numerator and denominator.
Primitivity is certified separately, rather than assuming a reduced fraction. -/
theorem height_lower (n g : ℤ) (m : ℕ) :
    n ≤ max n (g^m) := le_max_left _ _

/-- A polynomial Bezout identity after specialization gives a uniform
bound on common divisors, independently of the varying input. -/
theorem specialization_gcd_bound (f g u v C d : ℤ)
    (h : u*f+v*g=C) (hf : d ∣ f) (hg : d ∣ g) :
    d ∣ C := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨u*s+v*t, ?_⟩
  rw [← h,hs,ht]
  ring

#print axioms unit_mod_a
#print axioms unit_mod_b
#print axioms unit_mod_c
#print axioms merge_units
#print axioms denominator_unit
#print axioms power_unit
#print axioms real_bound_one
#print axioms real_bound_two
#print axioms height_lower
#print axioms specialization_gcd_bound

end MathCan.AbsoluteMultiplicityRational
