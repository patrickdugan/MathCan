import Mathlib

/-! Small supporting lemmas for family 380. These are independent of the upstream
proof and are submitted for Lean replay; not a formalization of Smale's problem. -/
namespace MathCan.Family380

theorem positive_row_scale_iff (s a b : ℚ) (hs : 0 < s) :
    s * a ≤ s * b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! hn
    have hp := mul_pos hs (sub_pos.mpr hn)
    nlinarith
  · intro h
    have hp := mul_nonneg (le_of_lt hs) (sub_nonneg.mpr h)
    nlinarith

-- Apply with x the current coordinate, y the fixed-point coordinate and
-- u the next coordinate. A sup-norm contraction provides the bound
-- only when |x-y| attains the full max-norm error.
theorem extremal_residual_up (x y u k : ℝ) (hxy : x < y) (hk : k < 1)
    (hb : |u - y| ≤ k * |x - y|) : x < u := by
  have ha : |x - y| = y - x := by
    rw [abs_of_neg (sub_neg.mpr hxy)]
    ring
  rw [ha] at hb
  have hl := (abs_le.mp hb).1
  have hp := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hxy)
  nlinarith

theorem extremal_residual_down (x y u k : ℝ) (hxy : y < x) (hk : k < 1)
    (hb : |u - y| ≤ k * |x - y|) : u < x := by
  rw [abs_of_pos (sub_pos.mpr hxy)] at hb
  have hu := (abs_le.mp hb).2
  have hp := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hxy)
  nlinarith

-- Finite/nonadaptive certificate principle; no finiteness assumption needed
-- for the logical implication itself.
theorem pair_separation {H Q L S : Type*}
    (compatible : H → Q → L → Prop) (sign : H → S)
    (queries : Set Q) (answers : Q → L)
    (sep : ∀ h g, sign h ≠ sign g →
      ∃ q ∈ queries, ∀ z, ¬ (compatible h q z ∧ compatible g q z))
    (h g : H)
    (hh : ∀ q ∈ queries, compatible h q (answers q))
    (hg : ∀ q ∈ queries, compatible g q (answers q)) :
    sign h = sign g := by
  by_contra hne
  obtain ⟨q, hq, hsep⟩ := sep h g hne
  exact hsep (answers q) ⟨hh q hq, hg q hq⟩

end MathCan.Family380
