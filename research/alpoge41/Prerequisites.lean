import Std

set_option autoImplicit false
set_option warningAsError true

namespace Alpoge41

-- Independent elementary obligations; no imported frontier statement.
def natProduct : List Nat → Nat
  | [] => 1
  | x :: xs => x * natProduct xs

theorem product_zero (xs : List Nat) : natProduct xs = 0 ↔ 0 ∈ xs := by
  induction xs with
  | nil => simp [natProduct]
  | cons x xs ih =>
    change x * natProduct xs = 0 ↔ 0 ∈ x :: xs
    rw [Nat.mul_eq_zero, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

-- A degree-one specialization with the normalization made explicit.
theorem degree_one (a b : Nat)
    (h : ∀ d : Nat, 0 < d → a ≤ d * b) : a ≤ b := by
  simpa using h 1 (by decide)

-- Bounds abstracted as naturals; tower construction is outside this lemma.
theorem relax_bound (value sharp weak : Nat)
    (h : value ≤ sharp) (order : sharp ≤ weak) : value ≤ weak :=
  Nat.le_trans h order

def weight (b : Bool) : Nat := if b then 1 else 0

def count (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => weight (p x) + count p xs

theorem count_monotone (p q : Nat → Bool) (xs : List Nat)
    (h : ∀ x, p x = true → q x = true) : count p xs ≤ count q xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have step : weight (p x) ≤ weight (q x) := by
      by_cases hp : p x = true
      · simp [weight, hp, h x hp]
      · simp [weight, hp]
    simpa [count] using Nat.add_le_add step ih

def zeroWithin (z : Nat → Bool) : Nat → Bool
  | 0 => z 0
  | n + 1 => zeroWithin z n || z (n + 1)

theorem zeroWithin_iff (z : Nat → Bool) (n : Nat) :
    zeroWithin z n = true ↔ ∃ k, k ≤ n ∧ z k = true := by
  induction n with
  | zero =>
    constructor
    · intro hz
      exact ⟨0, Nat.le_refl 0, hz⟩
    · rintro ⟨k, hk, hz⟩
      have heq : k = 0 := by omega
      simpa [zeroWithin, heq] using hz
  | succ n ih =>
    change (zeroWithin z n || z (n + 1)) = true ↔ ∃ k, k ≤ n + 1 ∧ z k = true
    simp only [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, hz⟩ | hz)
      · exact ⟨k, by omega, hz⟩
      · exact ⟨n + 1, Nat.le_refl _, hz⟩
    · rintro ⟨k, hk, hz⟩
      by_cases hkn : k ≤ n
      · exact Or.inl ⟨k, hkn, hz⟩
      · have heq : k = n + 1 := by omega
        exact Or.inr (heq ▸ hz)

-- A Boolean decision procedure once a complete bound is supplied.
theorem bounded_zero_decision (z : Nat → Bool) (n : Nat)
    (complete : ∀ k, z k = true → k ≤ n) :
    zeroWithin z n = true ↔ ∃ k, z k = true := by
  constructor
  · intro h
    obtain ⟨k, _, hz⟩ := (zeroWithin_iff z n).mp h
    exact ⟨k, hz⟩
  · rintro ⟨k, hz⟩
    exact (zeroWithin_iff z n).mpr ⟨k, complete k hz, hz⟩

-- Negative fixtures: a zero divisor, wrong normalization, reversed bound,
-- failed inclusion, and an omitted completeness hypothesis.
theorem zero_divisor_control : 2 * 3 % 6 = 0 ∧ 2 % 6 ≠ 0 ∧ 3 % 6 ≠ 0 := by decide
theorem degree_control : 7 ≤ 2 * 4 ∧ ¬ 7 ≤ 4 := by decide
theorem bound_control : 7 ≤ 9 ∧ ¬ 7 ≤ 5 := by decide
theorem count_control : ¬ count (fun _ => true) [1] ≤ count (fun _ => false) [1] := by decide
theorem zero_control : zeroWithin (fun k => k == 4) 3 = false ∧ ((4 : Nat) == 4) = true := by decide

#print axioms product_zero
#print axioms degree_one
#print axioms relax_bound
#print axioms count_monotone
#print axioms zeroWithin_iff
#print axioms bounded_zero_decision
#print axioms zero_divisor_control
#print axioms degree_control
#print axioms bound_control
#print axioms count_control
#print axioms zero_control

end Alpoge41
