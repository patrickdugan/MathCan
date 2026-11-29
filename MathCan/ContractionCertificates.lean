import Std
import Lean

namespace MathCan.ContractionCertificates

/-- Integer-scaled residual certificate: q > p represents gamma = p/q.
    The distance and residual are nonnegative integer upper bounds.
    Multiplication is kept explicit to avoid division and rounding. -/
theorem residualScaled (q p d r : Int)
    (h : q * d ≤ q * r + p * d) :
    (q - p) * d ≤ q * r := by
  simp [Int.sub_mul]
  omega

/-- A residual budget yields an error certificate in scaled units. -/
theorem stoppingScaled (q p d r budget : Int)
    (h : q * d ≤ q * r + p * d)
    (hb : q * r ≤ (q - p) * budget) :
    (q - p) * d ≤ (q - p) * budget :=
  Int.le_trans (residualScaled q p d r h) hb

/-- Exact zero-defect intertwining sends fixed points to fixed points. -/
theorem quotientFixed {A B : Type} (T : A → A) (U : B → B)
    (Q : A → B) (x : A)
    (commutes : ∀ a, Q (T a) = U (Q a))
    (fixed : T x = x) : U (Q x) = Q x := by
  rw [← commutes x, fixed]

/-- A unique quotient fixed point identifies the compressed solution. -/
theorem quotientUnique {A B : Type} (T : A → A) (U : B → B)
    (Q : A → B) (x : A) (y : B)
    (commutes : ∀ a, Q (T a) = U (Q a))
    (fixed : T x = x)
    (unique : ∀ z, U z = z → z = y) :
    Q x = y :=
  unique (Q x) (quotientFixed T U Q x commutes fixed)

end MathCan.ContractionCertificates
