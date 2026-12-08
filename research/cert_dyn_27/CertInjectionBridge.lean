import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CertDyn27

/-- Independent operand radii add under ideal-real injection. -/
theorem sumBox (x y a b r s : ℝ)
    (hx : a-r ≤ x ∧ x ≤ a+r)
    (hy : b-s ≤ y ∧ y ≤ b+s) :
    a+b-(r+s) ≤ x+y ∧ x+y ≤ a+b+(r+s) := by
  constructor
  · linarith only [hx.1, hy.1]
  · linarith only [hx.2, hy.2]

/-- The image of an interval under a monotone rounding map is
contained in the rounded endpoint interval. Monotonicity of IEEE
round-to-nearest is an explicit analytic premise here. -/
theorem monotoneImage (f : ℝ → ℝ) (lo hi x : ℝ)
    (hm : Monotone f) (hx : lo ≤ x ∧ x ≤ hi) :
    f lo ≤ f x ∧ f x ≤ f hi :=
  ⟨hm hx.1, hm hx.2⟩

/-- A coordinatewise injection image enclosure composes with an
already certified region. The neural predicate is a premise. -/
theorem injectionTransfer {X Y : Type*} (f : X → Y)
    (source : X → Prop) (region : Y → Prop) (correct : Y → Prop)
    (himage : ∀ x, source x → region (f x))
    (hcert : ∀ y, region y → correct y) :
    ∀ x, source x → correct (f x) := by
  intro x hx
  exact hcert _ (himage _ hx)

end CertDyn27

#print axioms CertDyn27.sumBox
#print axioms CertDyn27.monotoneImage
#print axioms CertDyn27.injectionTransfer
