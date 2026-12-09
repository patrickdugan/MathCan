import Mathlib.Tactic

/-! ABS-11: finite moment and corrected Gram determinant certificate lemmas.
These are elementary supporting inequalities, not a formalization of the GRH source. -/
namespace MathCan.AbsoluteMultiplicitySlope

theorem sum_square_step (n s q x : ℚ) (hn : 0 < n)
    (h : s^2 ≤ n*q) : (x+s)^2 ≤ (n+1)*(x^2+q) := by
  have h1 : 0 ≤ (n+1)*(n*q-s^2) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr h)
  have hp : 0 ≤ n*((n+1)*(x^2+q)-(x+s)^2) := by
    calc
      0 ≤ (n+1)*(n*q-s^2)+(n*x-s)^2 := add_nonneg h1 (sq_nonneg _)
      _ = n*((n+1)*(x^2+q)-(x+s)^2) := by ring
  by_contra! hbad
  exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hn (sub_neg.mpr hbad))

/-- Cauchy bound for a list of nonzero eigenvalues once a spectral
decomposition has been provided. -/
theorem list_sum_square (xs : List ℚ) :
    xs.sum^2 ≤ (xs.length : ℚ)*(xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hn : 0 < ((y::ys : List ℚ).length : ℚ) := by simp
      have h := sum_square_step ((y::ys : List ℚ).length : ℚ)
        (y::ys).sum ((y::ys).map (fun z : ℚ => z^2)).sum x hn ih
      simpa using h

/-- Normalized arithmetic consequence of a rank/second-moment bound:
rank*(1+eta) >= n*(1-beta)^2. -/
theorem rank_defect (n r beta eta : ℚ)
    (hn : 0 ≤ n) (hr : r ≤ n) (he : 0 ≤ eta)
    (h : n*(1-beta)^2 ≤ r*(1+eta)) :
    n-r ≤ n*(2*beta+eta) := by
  have h1 : 0 ≤ n*beta^2 := mul_nonneg hn (sq_nonneg _)
  have h2 : 0 ≤ (n-r)*eta := mul_nonneg (sub_nonneg.mpr hr) he
  nlinarith only [h,h1,h2]

/-- Scaling the two basis vectors changes the Gram determinant by
the square of the product of the two clearing scalars. -/
theorem gram_scale (u v w C G : ℚ) :
    (C^2*u)*(G^2*w)-(C*G*v)^2 = C^2*G^2*(u*w-v^2) := by ring

theorem gram_hadamard (u v w B : ℚ) (hu : 0 ≤ u) (hw : w ≤ B) :
    u*w-v^2 ≤ u*B := by
  have h : u*w ≤ u*B := mul_le_mul_of_nonneg_left hw hu
  nlinarith only [h,sq_nonneg v]

/-- The independent integrality and nonvanishing premise supplies
a positive integer corrected determinant. The upper bound follows. -/
theorem corrected_budget (u v w B K : ℚ) (z : ℤ)
    (hu : 0 ≤ u) (hw : w ≤ B) (hK : 0 ≤ K)
    (hz : 1 ≤ z) (hdet : K*(u*w-v^2) = (z : ℚ)) :
    1 ≤ K*u*B := by
  have hz' : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz
  have h := mul_le_mul_of_nonneg_left (gram_hadamard u v w B hu hw) hK
  rw [hdet] at h
  calc
    1 ≤ (z : ℚ) := hz'
    _ ≤ K*(u*B) := h
    _ = K*u*B := by ring

/-- Numerical cancellation step after independent upper and lower bounds
have been supplied. -/
theorem main_term_cancels (main rem m fill upperLoss lowerLoss V : ℚ)
    (hlo : main-lowerLoss ≤ V)
    (hhi : V ≤ main-fill*m*rem+upperLoss) :
    fill*m*rem ≤ upperLoss+lowerLoss := by linarith

#print axioms sum_square_step
#print axioms list_sum_square
#print axioms rank_defect
#print axioms gram_scale
#print axioms gram_hadamard
#print axioms corrected_budget
#print axioms main_term_cancels

end MathCan.AbsoluteMultiplicitySlope
