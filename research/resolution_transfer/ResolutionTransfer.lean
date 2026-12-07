import Init

/-! MCR-01: candidate logical lemmas. These require pinned Lean verification.
    No claim is made about the Resolution library or geometric resolution. -/
namespace MathCan.ResolutionTransfer

/-- Endpoint inequalities imply any nonnegative integral weighted inequality.
    Clearing denominators gives the finite rational affine certificate. -/
theorem endpointMix (a b c d u v : Nat)
    (h₁ : a ≤ b) (h₂ : c ≤ d) :
    u * a + v * c ≤ u * b + v * d := by
  exact Nat.add_le_add (Nat.mul_le_mul_left u h₁) (Nat.mul_le_mul_left v h₂)

/-- Pointwise compatible sections on a cover can be assembled. This is a
    set-theoretic lemma, not a scheme or sheaf gluing theorem. -/
theorem glueFunctions {X I A : Type} (U : I → X → Prop)
    (sections : I → X → A)
    (cover : ∀ x, ∃ i, U i x)
    (agree : ∀ i j x, U i x → U j x → sections i x = sections j x) :
    ∃ f : X → A, ∀ i x, U i x → f x = sections i x := by
  classical
  let f : X → A := fun x => sections (Classical.choose (cover x)) x
  refine ⟨f, ?_⟩
  intro i x hx
  exact agree (Classical.choose (cover x)) i x (Classical.choose_spec (cover x)) hx

theorem glueUnique {X I A : Type} (U : I → X → Prop)
    (sections : I → X → A)
    (cover : ∀ x, ∃ i, U i x)
    (f g : X → A)
    (hf : ∀ i x, U i x → f x = sections i x)
    (hg : ∀ i x, U i x → g x = sections i x) : f = g := by
  funext x
  obtain ⟨i, hi⟩ := cover x
  exact (hf i x hi).trans (hg i x hi).symm

/-- A strictly decreasing observable cannot hold on a two-cycle. -/
theorem noRankTwoCycle {S : Type} (rank : S → Nat) (x y : S)
    (hxy : rank y < rank x) (hyx : rank x < rank y) : False :=
  Nat.lt_irrefl (rank x) (Nat.lt_trans hyx hxy)

end MathCan.ResolutionTransfer

#print axioms MathCan.ResolutionTransfer.endpointMix
#print axioms MathCan.ResolutionTransfer.glueFunctions
#print axioms MathCan.ResolutionTransfer.glueUnique
#print axioms MathCan.ResolutionTransfer.noRankTwoCycle
