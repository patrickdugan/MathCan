import MathCan.MemoryProjection

/-!
SDA-RC-01: exact integer certificates for policy-relative residual memory.

This module is an independent abstraction of the residual retrieval identity,
not a replay of the upstream SDA Lean/Mathlib formalization. The readout is
any integer-valued function; the SDA linear readout instantiates it by
additivity. Coordinatewise vector statements follow by function extensionality.
The bounds assume residual smoothness; they do not establish it for a model.
-/

namespace MathCan.SDAResidualCompactification

def residual {K : Type} (read target : K → Int) (q : K) : Int :=
  target q - read q

def corrected {K : Type} (read : K → Int) (q k : K) (value : Int) : Int :=
  read q - read k + value

theorem exact_anchor {K : Type} (read : K → Int) (k : K) (value : Int) :
    corrected read k k value = value := by
  simp [corrected]

theorem residual_identity {K : Type} (read target : K → Int) (q k : K) :
    corrected read q k (target k) - target q =
      residual read target k - residual read target q := by
  unfold corrected residual
  omega

theorem same_residual_fiber_exact {K : Type} (read target : K → Int) (q k : K)
    (h : residual read target k = residual read target q) :
    corrected read q k (target k) = target q := by
  have herror := residual_identity read target q k
  rw [h] at herror
  omega

/-- Conditional signed Lipschitz/covering bound, where budget can be L*d(q,k).
    The residual modulus is a hypothesis, not a derived property. -/
theorem residual_cover_bound {K : Type} (read target : K → Int) (q k : K)
    (budget : Int)
    (lo : -budget ≤ residual read target k - residual read target q)
    (hi : residual read target k - residual read target q ≤ budget) :
    -budget ≤ corrected read q k (target k) - target q ∧
      corrected read q k (target k) - target q ≤ budget := by
  rw [residual_identity]
  exact ⟨lo, hi⟩

theorem stale_anchor_identity {K : Type} (read target : K → Int) (q k : K)
    (cached : Int) :
    corrected read q k cached - target q =
      (residual read target k - residual read target q) + (cached - target k) := by
  unfold corrected residual
  omega

/-- Retrieval error and staleness have additive signed error budgets. -/
theorem stale_anchor_bound {K : Type} (read target : K → Int) (q k : K)
    (cached cover drift : Int)
    (hlo : -cover ≤ residual read target k - residual read target q)
    (hhi : residual read target k - residual read target q ≤ cover)
    (dlo : -drift ≤ cached - target k)
    (dhi : cached - target k ≤ drift) :
    -(cover + drift) ≤ corrected read q k cached - target q ∧
      corrected read q k cached - target q ≤ cover + drift := by
  rw [stale_anchor_identity]
  constructor <;> omega

/-- Perfect anchor retrieval for a vector-valued function, coordinatewise. -/
theorem vector_exact_anchor {K I : Type} (read : K → I → Int)
    (k : K) (value : I → Int) :
    (fun i => corrected (fun q => read q i) k k (value i)) = value := by
  funext i
  exact exact_anchor (fun q => read q i) k (value i)

def savedCost (weight loss : Nat) : Nat := weight * loss

/-- Exchange lemma for independent exact-hit gains, equal slot sizes.
    A larger saved cost gives a weakly smaller remaining budget.
    This assumes no overlapping coverage, false hits or state interaction. -/
theorem weighted_exchange (base wa la wb lb : Nat)
    (h : savedCost wb lb ≤ savedCost wa la) :
    base - savedCost wa la ≤ base - savedCost wb lb := by
  omega

/-- Frequency and loss alone can both misrank the product objective. -/
theorem priority_product_counterexample :
    (8 : Nat) > 4 ∧ (9 : Nat) > 5 ∧
    savedCost 8 1 < savedCost 4 5 ∧
    savedCost 1 9 < savedCost 4 5 := by
  decide

/-- An accepted but inappropriate anchor can corrupt an exact base read. -/
theorem ungated_anchor_can_harm :
    corrected (fun x : Int => x) 0 1 0 = -1 ∧
      (fun x : Int => x) 0 = 0 := by
  decide

/-- Two adjacent local maps compose into a nonlocal path. This proves
    reachability of one cross-block interaction, not universal expressivity. -/
def hopA (x : Int × Int × Int) : Int × Int × Int :=
  (0, x.1, 0)

def hopB (x : Int × Int × Int) : Int × Int × Int :=
  (0, 0, x.2.1)

theorem composed_local_hops_transport (x : Int) :
    hopA (x, 0, 0) = (0, x, 0) ∧
    hopB (hopA (x, 0, 0)) = (0, 0, x) := by
  exact ⟨rfl, rfl⟩

#print axioms exact_anchor
#print axioms residual_identity
#print axioms same_residual_fiber_exact
#print axioms residual_cover_bound
#print axioms stale_anchor_bound
#print axioms vector_exact_anchor
#print axioms weighted_exchange
#print axioms composed_local_hops_transport

end MathCan.SDAResidualCompactification
