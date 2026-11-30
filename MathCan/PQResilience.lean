import Init

namespace MathCan.PQResilience

-- The finite authorization model. These lemmas are not computational
-- cryptographic security reductions.
def hybrid (ec hash : Bool) : Bool := ec && hash

theorem hybrid_left (ec hash : Bool) (h : hybrid ec hash = true) :
    ec = true := by
  cases ec <;> cases hash <;> simp [hybrid] at h ⊢

theorem hybrid_right (ec hash : Bool) (h : hybrid ec hash = true) :
    hash = true := by
  cases ec <;> cases hash <;> simp [hybrid] at h ⊢

theorem hybrid_false_left (hash : Bool) : hybrid false hash = false := by
  cases hash <;> rfl

theorem hybrid_false_right (ec : Bool) : hybrid ec false = false := by
  cases ec <;> rfl

theorem fallback_bypass (ec hash : Bool) :
    (hybrid ec hash || ec) = ec := by
  cases ec <;> cases hash <;> rfl

theorem disjoint_deadline (now deadline : Nat)
    (h : now < deadline) : ¬ deadline ≤ now := by
  exact Nat.not_le_of_gt h

end MathCan.PQResilience
