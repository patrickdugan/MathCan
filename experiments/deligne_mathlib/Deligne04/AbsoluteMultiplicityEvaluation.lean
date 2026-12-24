import Mathlib.Tactic

/-! ABS-08: signed coefficient lattice and active evaluation lower bound.
The complete lattice basis and infinite-family argument are in the report. -/
namespace MathCan.AbsoluteMultiplicityEvaluation

/-- The signed coordinates are an integral basis parametrization at rank four. -/
theorem rank_four_membership (X Y Z g0 g1 g2 g3 : ℤ) :
    (X ∣ g0 ∧ Y ∣ g3 ∧ Z ∣ g0+g1+g2+g3) ↔
    ∃ i j k l : ℤ, g0=X*i ∧ g3=Y*j ∧ g2=l ∧
      g1=Z*k-X*i-Y*j-l := by
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩
    refine ⟨i,j,k,g2,hi,hj,rfl,?_⟩
    rw [hi,hj] at hk
    omega
  · rintro ⟨i,j,k,l,hi,hj,hl,hm⟩
    refine ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,?_⟩⟩
    rw [hi,hj,hl,hm]
    ring

/-- The cheap marked section has exact zeros at all boundary evaluations. -/
def cheapSection (k : ℕ) (a b : ℤ) := a^(k+1)*b*(a+b)

theorem cheap_boundary (k : ℕ) :
    cheapSection k 0 1 = 0 ∧ cheapSection k 1 0 = 0 ∧
    cheapSection k 1 (-1) = 0 := by
  simp [cheapSection,pow_succ]

theorem cheap_positive (k : ℕ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    0 < cheapSection k a b := by
  unfold cheapSection
  positivity

theorem sum_square_step (n s q x : ℤ) (hn : 0 < n)
    (h : s^2 ≤ n*q) : (x+s)^2 ≤ (n+1)*(x^2+q) := by
  have h1 : 0 ≤ (n+1)*(n*q-s^2) :=
    mul_nonneg (by omega) (sub_nonneg.mpr h)
  have hp : 0 ≤ n*((n+1)*(x^2+q)-(x+s)^2) := by
    calc
      0 ≤ (n+1)*(n*q-s^2)+(n*x-s)^2 := add_nonneg h1 (sq_nonneg _)
      _ = n*((n+1)*(x^2+q)-(x+s)^2) := by ring
  by_contra! hbad
  exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hn (sub_neg.mpr hbad))

theorem list_sum_square (xs : List ℤ) :
    xs.sum^2 ≤ (xs.length : ℤ)*(xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hn : 0 < ((y::ys : List ℤ).length : ℤ) := by simp
      have h := sum_square_step ((y::ys : List ℤ).length : ℤ)
        (y::ys).sum ((y::ys).map (fun z : ℤ => z^2)).sum x hn ih
      simpa using h

theorem nonzero_multiple_square (z k : ℤ) (hk : k ≠ 0) :
    z^2 ≤ (z*k)^2 := by
  have hk2 : 1 ≤ k^2 := by
    by_cases hp : 0 < k
    · have h : 0 ≤ (k-1)*(k+1) := mul_nonneg (by omega) (by omega)
      nlinarith
    · have h : 0 ≤ (-k-1)*(-k+1) := mul_nonneg (by omega) (by omega)
      nlinarith
  rw [mul_pow]
  calc
    z^2=z^2*1 := by ring
    _ ≤ z^2*k^2 := mul_le_mul_of_nonneg_left hk2 (sq_nonneg _)

theorem active_sum_lower (xs : List ℤ) (z k : ℤ) (hk : k ≠ 0)
    (hs : xs.sum=z*k) :
    z^2 ≤ (xs.length : ℤ)*(xs.map (fun x => x^2)).sum := by
  have h := list_sum_square xs
  rw [hs] at h
  exact le_trans (nonzero_multiple_square z k hk) h

/-- Moving one unit from the larger coordinate to the smaller decreases
squared norm whenever their integer difference is at least two. -/
theorem balancing_step (x y : ℤ) (h : y+2 ≤ x) :
    (x-1)^2+(y+1)^2 < x^2+y^2 := by
  have he : x^2+y^2-((x-1)^2+(y+1)^2)=2*(x-y-1) := by ring
  omega

#print axioms rank_four_membership
#print axioms cheap_boundary
#print axioms cheap_positive
#print axioms sum_square_step
#print axioms list_sum_square
#print axioms nonzero_multiple_square
#print axioms active_sum_lower
#print axioms balancing_step

end MathCan.AbsoluteMultiplicityEvaluation
