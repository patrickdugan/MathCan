import Lean

/-! Finite, integer-scaled coefficient certificates for two rank-two
Frobenius algebras. false = 1; true = x. dual = true selects x^2 = 0,
otherwise x^2 = 1. The coproduct scale is 1 or 8 respectively. -/
namespace CobordismFinite

def sum2 (f : Bool → Int) : Int := f false + f true

def kr (a b : Bool) : Int := if a = b then 1 else 0

def mulC (dual a b c : Bool) : Int :=
  match a, b, c with
  | false, false, false => 1
  | false, true, true => 1
  | true, false, true => 1
  | true, true, false => if dual then 0 else 1
  | _, _, _ => 0

def copC (dual a b c : Bool) : Int :=
  if dual then
    match a, b, c with
    | false, false, true => 1
    | false, true, false => 1
    | true, true, true => 1
    | _, _, _ => 0
  else
    match a, b, c with
    | false, false, false => 3
    | false, true, true => 3
    | true, false, true => 3
    | true, true, false => 3
    | _, _, _ => 1

def scale (dual : Bool) : Int := if dual then 1 else 8

def tr (dual a : Bool) : Int :=
  if dual then (if a then 1 else 0) else (if a then -1 else 3)

theorem leftUnit (d a b : Bool) : mulC d false a b = kr a b := by
  cases d <;> cases a <;> cases b <;> decide

theorem rightUnit (d a b : Bool) : mulC d a false b = kr a b := by
  cases d <;> cases a <;> cases b <;> decide

theorem comm (d a b c : Bool) : mulC d a b c = mulC d b a c := by
  cases d <;> cases a <;> cases b <;> cases c <;> decide

theorem cocomm (d a b c : Bool) : copC d a b c = copC d a c b := by
  cases d <;> cases a <;> cases b <;> cases c <;> decide

theorem leftCounit (d a b : Bool) :
    sum2 (fun t => tr d t * copC d a t b) = scale d * kr a b := by
  cases d <;> cases a <;> cases b <;> decide

theorem rightCounit (d a b : Bool) :
    sum2 (fun t => copC d a b t * tr d t) = scale d * kr a b := by
  cases d <;> cases a <;> cases b <;> decide

theorem assoc (d a b c j : Bool) :
    sum2 (fun t => mulC d a b t * mulC d t c j) =
    sum2 (fun t => mulC d b c t * mulC d a t j) := by
  cases d <;> cases a <;> cases b <;> cases c <;> cases j <;> decide

theorem coassoc (d a b c j : Bool) :
    sum2 (fun t => copC d a t j * copC d t b c) =
    sum2 (fun t => copC d a b t * copC d t c j) := by
  cases d <;> cases a <;> cases b <;> cases c <;> cases j <;> decide

theorem frobeniusLeft (d a b c j : Bool) :
    sum2 (fun t => mulC d a b t * copC d t c j) =
    sum2 (fun t => copC d b t j * mulC d a t c) := by
  cases d <;> cases a <;> cases b <;> cases c <;> cases j <;> decide

theorem frobeniusRight (d a b c j : Bool) :
    sum2 (fun t => mulC d a b t * copC d t c j) =
    sum2 (fun t => copC d a c t * mulC d t b j) := by
  cases d <;> cases a <;> cases b <;> cases c <;> cases j <;> decide

def pert (d : Bool) (q : Int) (a b c : Bool) : Int :=
  q * mulC d a b c +
    (if a = b ∧ c ≠ a then 1 else 0)

/-- Numerator of the sequential genus-two diagram. Both diagrams have
denominator (scale d)^2 * q^2 when q is positive. -/
def serial (d : Bool) (q : Int) : Int :=
  sum2 (fun a => sum2 (fun b => sum2 (fun e =>
    sum2 (fun c => sum2 (fun j => sum2 (fun o =>
      copC d false a b * pert d q a b e *
      copC d e c j * pert d q c j o * tr d o))))))

/-- Numerator of the nested split-split-merge-merge diagram. -/
def nested (d : Bool) (q : Int) : Int :=
  sum2 (fun a => sum2 (fun b => sum2 (fun c =>
    sum2 (fun j => sum2 (fun e => sum2 (fun o =>
      copC d false a b * copC d a c j *
      pert d q c j e * pert d q e b o * tr d o))))))

theorem splitCollision16 : nested false 16 = 25736 ∧ serial false 16 = 26008 := by
  decide

theorem dualCollision16 : nested true 16 = 1 ∧ serial true 16 = 0 := by
  decide

theorem splitCollision64 : nested false 64 = 397832 ∧ serial false 64 = 398872 := by
  decide

theorem dualCollision64 : nested true 64 = 1 ∧ serial true 64 = 0 := by
  decide

#print axioms assoc
#print axioms coassoc
#print axioms frobeniusLeft
#print axioms frobeniusRight
#print axioms splitCollision16
#print axioms dualCollision16
#print axioms splitCollision64
#print axioms dualCollision64

end CobordismFinite
