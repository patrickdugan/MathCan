import Mathlib.Tactic

/-! ABS-07: exact rank-two local certificates and the nondegenerate
length obstruction. The full lattice and infinite-family arguments are
in the research note. -/
namespace MathCan.AbsoluteMultiplicityVector

def q (u v : ℤ) : ℤ := u^2+v^2+(u+v)^2
def inner (u v x y : ℤ) : ℤ := 2*u*x+2*v*y+u*y+v*x
def cross (a b u v : ℤ) : ℤ := a*v-b*u

theorem gram_identity (a b u v : ℤ) :
    q a b*q u v-inner a b u v^2=3*(cross a b u v)^2 := by
  unfold q inner cross
  ring

theorem basis_det (X Y Z k : ℤ) :
    cross X (Y*k) 0 (Y*Z)=X*Y*Z := by
  unfold cross
  ring

theorem cross_local_forms (a b u v X Y Z ax by' cz ux vy wz : ℤ)
    (ha : a=X*ax) (hb : b=Y*by') (hc : a+b=Z*cz)
    (hu : u=X*ux) (hv : v=Y*vy) (hw : u+v=Z*wz) :
    X ∣ cross a b u v ∧ Y ∣ cross a b u v ∧ Z ∣ cross a b u v := by
  refine ⟨⟨ax*v-b*ux, ?_⟩,⟨a*vy-by'*u, ?_⟩,⟨a*wz-cz*u, ?_⟩⟩
  · unfold cross
    rw [ha,hu]
    ring
  · unfold cross
    rw [hb,hv]
    ring
  · calc
      cross a b u v=a*(u+v)-(a+b)*u := by unfold cross; ring
      _=Z*(a*wz-cz*u) := by rw [hw,hc]; ring

theorem merge_dvd (m n w s t : ℤ) (h : s*m+t*n=1)
    (hm : m ∣ w) (hn : n ∣ w) : m*n ∣ w := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := hn
  refine ⟨s*j+t*i,?_⟩
  linear_combination s*m*hj+t*n*hi-w*h

theorem unit_cancel (m t w s j k : ℤ)
    (h : s*t=1+m*j) (hw : t*w=m*k) :
    w=m*(s*k-j*w) := by
  calc
    w=(s*t-m*j)*w := by rw [h]; ring
    _=s*(t*w)-m*j*w := by ring
    _=m*(s*k-j*w) := by rw [hw]; ring

/-- The determinant congruence recovers the three local linear
conditions using explicit modular inverse certificates. -/
theorem cross_recovers_local (a b u v X Y Z ax by' cz k sx sy sz jx jy jz : ℤ)
    (ha : a=X*ax) (hb : b=Y*by') (hc : a+b=Z*cz)
    (hd : cross a b u v=X*Y*Z*k)
    (hx : sx*b=1+X*jx) (hy : sy*a=1+Y*jy) (hz : sz*a=1+Z*jz) :
    X ∣ u ∧ Y ∣ v ∧ Z ∣ (u+v) := by
  have hu : b*u=X*(ax*v-Y*Z*k) := by
    calc
      b*u=a*v-cross a b u v := by unfold cross; ring
      _=X*(ax*v-Y*Z*k) := by rw [hd,ha]; ring
  have hv : a*v=Y*(by'*u+X*Z*k) := by
    calc
      a*v=b*u+cross a b u v := by unfold cross; ring
      _=Y*(by'*u+X*Z*k) := by rw [hd,hb]; ring
  have hw : a*(u+v)=Z*(cz*u+X*Y*k) := by
    calc
      a*(u+v)=(a+b)*u+cross a b u v := by unfold cross; ring
      _=Z*(cz*u+X*Y*k) := by rw [hd,hc]; ring
  exact ⟨⟨_,unit_cancel X b u sx jx _ hx hu⟩,
         ⟨_,unit_cancel Y a v sy jy _ hy hv⟩,
         ⟨_,unit_cancel Z a (u+v) sz jz _ hz hw⟩⟩

theorem parallel_multiple (a b u v x y : ℤ)
    (h : x*a+y*b=1) (hc : cross a b u v=0) :
    ∃ k : ℤ, u=k*a ∧ v=k*b := by
  unfold cross at hc
  refine ⟨x*u+y*v,?_,?_⟩
  · linear_combination -u*h-y*hc
  · linear_combination -v*h+x*hc

/-- Excluding the line u+v=0 imposes a squared length at least 3Z²/2. -/
theorem nondegenerate_lower (u v Z k : ℤ)
    (hZ : 0 < Z) (hk : k ≠ 0) (hs : u+v=Z*k) :
    3*Z^2 ≤ 2*q u v := by
  have hk2 : 1 ≤ k^2 := by
    by_cases hp : 0 < k
    · have h : 0 ≤ (k-1)*(k+1) := mul_nonneg (by omega) (by omega)
      nlinarith
    · have h : 0 ≤ (-k-1)*(-k+1) := mul_nonneg (by omega) (by omega)
      nlinarith
  have hsq : Z^2 ≤ (u+v)^2 := by
    rw [hs,mul_pow]
    calc
      Z^2=Z^2*1 := by ring
      _ ≤ Z^2*k^2 := mul_le_mul_of_nonneg_left hk2 (sq_nonneg Z)
  have hq : 2*q u v=3*(u+v)^2+(u-v)^2 := by unfold q; ring
  nlinarith only [hsq,hq,sq_nonneg (u-v)]

theorem axis_vector_norm (t : ℤ) : q t (-t)=2*t^2 := by unfold q; ring

theorem balanced_vector_norm (t : ℤ) : q t t=6*t^2 := by unfold q; ring

theorem primitive_control_norm (t : ℤ) : q (t-1) (t+1)=6*t^2+2 := by
  unfold q
  ring

#print axioms gram_identity
#print axioms basis_det
#print axioms cross_local_forms
#print axioms merge_dvd
#print axioms unit_cancel
#print axioms cross_recovers_local
#print axioms parallel_multiple
#print axioms nondegenerate_lower
#print axioms axis_vector_norm
#print axioms balanced_vector_norm
#print axioms primitive_control_norm

end MathCan.AbsoluteMultiplicityVector
