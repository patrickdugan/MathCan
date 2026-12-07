import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CertDyn17

/-- A certified image enclosure can be composed with a separately
certified target region. -/
theorem composeRegion {X Y : Type*} (f : X → Y)
    (input : X → Prop) (image target : Y → Prop)
    (himage : ∀ x, input x → image (f x))
    (hlink : ∀ y, image y → target y) :
    ∀ x, input x → target (f x) := by
  intro x hx
  exact hlink _ (himage x hx)

/-- Coordinatewise containment is a sufficient link between boxes. -/
theorem boxLink {ι : Type*} (l u a b y : ι → ℝ)
    (hl : ∀ i, a i ≤ l i) (hu : ∀ i, u i ≤ b i)
    (hy : ∀ i, l i ≤ y i ∧ y i ≤ u i) :
    ∀ i, a i ≤ y i ∧ y i ≤ b i := by
  intro i
  exact ⟨(hl i).trans (hy i).1, (hy i).2.trans (hu i)⟩

/-- A positive final signed margin certifies the composite function. -/
theorem compositeMargin {X Y : Type*} (f : X → Y) (m : Y → ℝ)
    (input : X → Prop) (target : Y → Prop) (lower : ℝ)
    (hlink : ∀ x, input x → target (f x))
    (hmargin : ∀ y, target y → lower ≤ m y)
    (hpos : 0 < lower) :
    ∀ x, input x → 0 < m (f x) := by
  intro x hx
  exact hpos.trans_le (hmargin _ (hlink x hx))

/-- A direct image certificate and a linked target certificate can
establish different labels without weakening either certificate. -/
theorem unionCertified {X Y J : Type*} (f : X → Y) (m : J → Y → ℝ)
    (input : X → Prop) (direct linked : J → Prop)
    (hd : ∀ j, direct j → ∀ x, input x → 0 < m j (f x))
    (hl : ∀ j, linked j → ∀ x, input x → 0 < m j (f x)) :
    ∀ j, direct j ∨ linked j → ∀ x, input x → 0 < m j (f x) := by
  intro j hj x hx
  rcases hj with hj | hj
  · exact hd j hj x hx
  · exact hl j hj x hx

end CertDyn17

#print axioms CertDyn17.composeRegion
#print axioms CertDyn17.boxLink
#print axioms CertDyn17.compositeMargin
#print axioms CertDyn17.unionCertified
