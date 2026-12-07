import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CertDyn01

noncomputable section

/-- A uniform Lipschitz certificate on the unit interval, proved algebraically.
This covers every pair of real points, not just samples. -/
set_option maxHeartbeats 1000000 in
theorem cubicLipschitz (u v x y : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(u*x+v*x^3)-(u*y+v*y^3)| ≤ (u+3*v)* |x-y| := by
  have hxx : |x| * |x| ≤ 1 := by
    calc
      _ ≤ (1:ℝ)*1 := mul_le_mul hx hx (abs_nonneg x) (by norm_num)
      _ = _ := by norm_num
  have hxy : |x| * |y| ≤ 1 := by
    calc
      _ ≤ (1:ℝ)*1 := mul_le_mul hx hy (abs_nonneg y) (by norm_num)
      _ = _ := by norm_num
  have hyy : |y| * |y| ≤ 1 := by
    calc
      _ ≤ (1:ℝ)*1 := mul_le_mul hy hy (abs_nonneg y) (by norm_num)
      _ = _ := by norm_num
  have hx2 : |x^2| ≤ 1 := by
    simpa only [abs_pow, pow_two] using hxx
  have hxy2 : |x*y| ≤ 1 := by
    simpa only [abs_mul] using hxy
  have hy2 : |y^2| ≤ 1 := by
    simpa only [abs_pow, pow_two] using hyy
  have hsum : |x^2+x*y+y^2| ≤ 3 := by
    have hfirst : |x^2+x*y| ≤ 1+1 :=
      (abs_add_le (x^2) (x*y)).trans (add_le_add hx2 hxy2)
    calc
      |x^2+x*y+y^2| ≤ |x^2+x*y| + |y^2| := abs_add_le (x^2+x*y) (y^2)
      _ ≤ (1+1)+1 := add_le_add hfirst hy2
      _ = 3 := by norm_num
  have hfactor : |u+v*(x^2+x*y+y^2)| ≤ u+3*v := by
    calc
      _ ≤ |u| + |v*(x^2+x*y+y^2)| := abs_add_le _ _
      _ = u+v* |x^2+x*y+y^2| := by rw [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u+v*3 := add_le_add (le_refl u) (mul_le_mul_of_nonneg_left hsum hv)
      _ = _ := by ring
  rw [show (u*x+v*x^3)-(u*y+v*y^3) = (x-y)*(u+v*(x^2+x*y+y^2)) by ring, abs_mul]
  calc
    _ ≤ |x-y| * (u+3*v) := mul_le_mul_of_nonneg_left hfactor (abs_nonneg _)
    _ = _ := mul_comm _ _

def step (z : ℝ × ℝ) : ℝ × ℝ := (2*z.2, z.1/4+z.1^3/64)
def box (z : ℝ × ℝ) : Prop := |z.1| ≤ 1 ∧ |z.2| ≤ 1
def radius (z : ℝ × ℝ) : ℝ := max |z.1| |z.2|
def distInf (x y : ℝ × ℝ) : ℝ := max |x.1-y.1| |x.2-y.2|

/-- The first loop can exit the unit box. -/
theorem transientExpansion : (step (0,1)).1 = 2 := by norm_num [step]

/-- Two loops contract the complete unit square with a uniform factor 7/8. -/
theorem twoStepLipschitz (x y : ℝ × ℝ) (hx : box x) (hy : box y) :
    distInf (step (step x)) (step (step y)) ≤ (7/8:ℝ)*distInf x y := by
  have h1 : |(step (step x)).1-(step (step y)).1| ≤ (7/8:ℝ)* |x.1-y.1| := by
    change |2*(x.1/4+x.1^3/64)-2*(y.1/4+y.1^3/64)| ≤ _
    rw [show 2*(x.1/4+x.1^3/64)-2*(y.1/4+y.1^3/64) =
      ((1/2:ℝ)*x.1+(1/32:ℝ)*x.1^3)-((1/2:ℝ)*y.1+(1/32:ℝ)*y.1^3) by ring]
    calc
      _ ≤ ((1/2:ℝ)+3*(1/32:ℝ))* |x.1-y.1| :=
        cubicLipschitz _ _ _ _ (by norm_num) (by norm_num) hx.1 hy.1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have h2 : |(step (step x)).2-(step (step y)).2| ≤ (7/8:ℝ)* |x.2-y.2| := by
    change |(2*x.2/4+(2*x.2)^3/64)-(2*y.2/4+(2*y.2)^3/64)| ≤ _
    rw [show (2*x.2/4+(2*x.2)^3/64)-(2*y.2/4+(2*y.2)^3/64) =
      ((1/2:ℝ)*x.2+(1/8:ℝ)*x.2^3)-((1/2:ℝ)*y.2+(1/8:ℝ)*y.2^3) by ring]
    calc
      _ ≤ ((1/2:ℝ)+3*(1/8:ℝ))* |x.2-y.2| :=
        cubicLipschitz _ _ _ _ (by norm_num) (by norm_num) hx.2 hy.2
      _ = _ := by ring
  unfold distInf
  exact max_le
    (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
    (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))

theorem radiusContraction (x : ℝ × ℝ) (hx : box x) :
    radius (step (step x)) ≤ (7/8:ℝ)*radius x := by
  have hz : box ((0,0):ℝ × ℝ) := by norm_num [box]
  have hzero : step (step ((0,0):ℝ × ℝ)) = (0,0) := by norm_num [step]
  have h := twoStepLipschitz x (0,0) hx hz
  rw [hzero] at h
  simpa only [distInf, radius, sub_zero] using h

theorem invariantTwoStep (x : ℝ × ℝ) (hx : box x) : box (step (step x)) := by
  have hrad : radius x ≤ 1 := max_le hx.1 hx.2
  have h := radiusContraction x hx
  have h' : radius (step (step x)) ≤ 1 := by linarith only [h,hrad]
  exact ⟨(le_max_left _ _).trans h', (le_max_right _ _).trans h'⟩

def iterate2 : ℕ → (ℝ × ℝ) → (ℝ × ℝ)
  | 0, x => x
  | n+1, x => step (step (iterate2 n x))

/-- Explicit error guarantee at every even visit. No asymptotic extrapolation
from finite tests is involved. -/
theorem evenOrbit (x : ℝ × ℝ) (hx : box x) (n : ℕ) :
    box (iterate2 n x) ∧ radius (iterate2 n x) ≤ (7/8:ℝ)^n*radius x := by
  induction n with
  | zero => exact ⟨hx, by simp [iterate2]⟩
  | succ n ih =>
    constructor
    · exact invariantTwoStep _ ih.1
    · change radius (step (step (iterate2 n x))) ≤ (7/8:ℝ)^(n+1)*radius x
      calc
        _ ≤ (7/8:ℝ)*radius (iterate2 n x) := radiusContraction _ ih.1
        _ ≤ (7/8:ℝ)*((7/8:ℝ)^n*radius x) :=
          mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = _ := by rw [pow_succ]; ring

end

end CertDyn01

#print axioms CertDyn01.cubicLipschitz
#print axioms CertDyn01.transientExpansion
#print axioms CertDyn01.twoStepLipschitz
#print axioms CertDyn01.radiusContraction
#print axioms CertDyn01.invariantTwoStep
#print axioms CertDyn01.evenOrbit
