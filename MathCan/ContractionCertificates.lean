import Std
import Lean

namespace MathCan.ContractionCertificates

/-- Integer-scaled residual certificate: q > p represents gamma = p/q.
    The distance and residual are nonnegative integer upper bounds.
    Multiplication is kept explicit to avoid division and rounding. -/
theorem residualScaled (q p d r : Int)
    (h : q * d ≤ q * r + p * d) :
    (q - p) * d ≤ q * r := by
  rw [Int.sub_mul]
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

/-- Defect plus contraction error gives a scaled quotient bound. -/
theorem approximateQuotientScaled (q p d defect : Int)
    (h : q * d ≤ q * defect + p * d) :
    (q - p) * d ≤ q * defect :=
  residualScaled q p d defect h

/-- Two error sources can be budgeted separately. -/
theorem combinedBudgetScaled (q p d residual defect budget : Int)
    (h : q * d ≤ q * (residual + defect) + p * d)
    (hb : q * (residual + defect) ≤ (q - p) * budget) :
    (q - p) * d ≤ (q - p) * budget :=
  stoppingScaled q p d (residual + defect) budget h hb

/-- The scaled bound can be attained exactly for every integer parameter pair. -/
theorem sharpScaled (q p k : Int) :
    (q - p) * (q * k) = q * ((q - p) * k) := by
  rw [← Int.mul_assoc, Int.mul_comm (q - p) q, Int.mul_assoc]

/-- Fixed-point observations alone need not identify a concrete state. -/
theorem collapsedObservationCounterexample :
    ∃ (Q : Bool → Unit) (T : Bool → Bool) (U : Unit → Unit),
      (∀ x, Q (T x) = U (Q x)) ∧
      T true = true ∧ T false = false ∧
      Q true = Q false ∧ true ≠ false := by
  exact ⟨fun _ => (), id, id, fun _ => rfl, rfl, rfl, rfl, by decide⟩

/-- A finite Boolean state space, represented recursively. -/
def BooleanState : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × BooleanState n

/-- Number of leaves in an explicit enumeration of Boolean states. -/
def explicitLeaves : Nat → Nat
  | 0 => 1
  | n + 1 => explicitLeaves n + explicitLeaves n

theorem explicitLeavesPow (n : Nat) : explicitLeaves n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [explicitLeaves, ih, Nat.pow_succ, Nat.mul_two]

/-- A decoder that recovers every concrete state forces injectivity. -/
theorem losslessEncodingInjective {A B : Type}
    (encode : A → B) (decode : B → A)
    (roundtrip : ∀ a, decode (encode a) = a)
    (a b : A) (collision : encode a = encode b) : a = b := by
  calc
    a = decode (encode a) := (roundtrip a).symm
    _ = decode (encode b) := congrArg decode collision
    _ = b := roundtrip b

/-- Exact quotient dynamics and a lossless decoder recover the concrete
    fixed point whenever the quotient fixed point is unique. -/
theorem decodedQuotientFixed {A B : Type}
    (T : A → A) (U : B → B) (Q : A → B) (D : B → A)
    (x : A) (y : B)
    (commutes : ∀ a, Q (T a) = U (Q a))
    (fixed : T x = x)
    (unique : ∀ z, U z = z → z = y)
    (roundtrip : D (Q x) = x) : D y = x := by
  rw [← quotientUnique T U Q x y commutes fixed unique]
  exact roundtrip

end MathCan.ContractionCertificates
