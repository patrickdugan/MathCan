import Init

/-!
# Rank-box certificate transport (DG-MESH-02B2)

Integer-valued ordered columns on a bounded domain impose exact gap bounds.
These bounds discharge some challenger comparisons without looking up target
scores; remaining comparisons must be verified explicitly. The theorems
concern mathematical soundness, not a wall-clock speedup.

The DataGoblin companion experiment is PR #160, mesh02_rankproof.py.
-/

namespace MathCan.RankBoxCertificate

/-- Strictly increasing integer coordinates have gaps at least rank gaps. -/
theorem lower_rank_gap
    (x : Nat → Int) (m : Nat)
    (strict : ∀ i j, i < j → j < m → x i < x j)
    (i j : Nat) (hij : i ≤ j) (hj : j < m) :
    (j : Int) - (i : Int) ≤ x j - x i := by
  induction j generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    omega
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst i
      omega
    · have hij' : i ≤ j := by omega
      have hj' : j < m := by omega
      have hprev := ih i hij' hj'
      have hstep := strict j (j + 1) (by omega) (by omega)
      omega

/-- The maximum gap is the minimum gap plus the unused domain slack.
    Here ranks are zero-based and the integer domain is [1,D]. -/
theorem bounded_rank_gap
    (x : Nat → Int) (m : Nat) (D : Int)
    (strict : ∀ i j, i < j → j < m → x i < x j)
    (bounds : ∀ r, r < m → 1 ≤ x r ∧ x r ≤ D)
    (i j : Nat) (hij : i ≤ j) (hj : j < m) :
    (j : Int) - (i : Int) ≤ x j - x i ∧
      x j - x i ≤ (j : Int) - (i : Int) + (D - (m : Int)) := by
  have hi : i < m := by omega
  have hlast : m - 1 < m := by omega
  have hzero : 0 < m := by omega
  have hleft := lower_rank_gap x m strict 0 i (by omega) hi
  have hright := lower_rank_gap x m strict j (m - 1) (by omega) hlast
  have hfirst := (bounds 0 hzero).1
  have hend := (bounds (m - 1) hlast).2
  constructor
  · exact lower_rank_gap x m strict i j hij hj
  · omega

/-- Weighted public rules in DG-MESH-02 use these two integer objectives.
    Coordinatewise lower/upper bounds suffice for lower bounds on score gaps. -/
theorem repair_lower_bound
    (a b c la ub uc : Int)
    (ha : la ≤ a) (hb : b ≤ ub) (hc : c ≤ uc) :
    2 * la - ub - uc ≤ 2 * a - b - c := by
  omega

theorem replication_lower_bound
    (a b c la ub lc : Int)
    (ha : la ≤ a) (hb : b ≤ ub) (hc : lc ≤ c) :
    la - 2 * ub + lc ≤ a - 2 * b + c := by
  omega

/-- A certificate may skip any comparison with a nonnegative sound lower
    bound, provided it verifies every unresolved challenger. -/
theorem residual_challenger_sound
    {Action : Type} (score lower : Action → Int) (p : Action)
    (sound : ∀ a, lower a ≤ score p - score a)
    (checked : ∀ a, lower a < 0 → score a ≤ score p) :
    ∀ a, score a ≤ score p := by
  intro a
  by_cases h : lower a < 0
  · exact checked a h
  · have hs := sound a
    omega

/-- Transport of an optimum through a canonical correspondence preserving
    feasibility and the score preorder. No uniqueness assumption is needed. -/
theorem transport_optimum
    {Action : Type} (u v : Action → Int) (F G : Action → Prop)
    (p : Action)
    (feas : ∀ a, F a ↔ G a)
    (order : ∀ a b, u a ≤ u b → v a ≤ v b)
    (hp : F p) (opt : ∀ a, F a → u a ≤ u p) :
    G p ∧ ∀ a, G a → v a ≤ v p := by
  refine ⟨(feas p).mp hp, ?_⟩
  intro a ha
  exact order a p (opt a ((feas a).mpr ha))

/-- A cheapest strictly better compliant challenger summarizes every other
    better challenger for a threshold constraint. -/
theorem cheapest_challenger_sound
    {Action : Type} (benefit cost : Action → Int)
    (compliant : Action → Prop) (threshold : Int) (p q : Action)
    (hp : compliant p ∧ cost p ≤ threshold)
    (qmin : ∀ a, compliant a → benefit p < benefit a → cost q ≤ cost a)
    (hq : threshold < cost q) :
    compliant p ∧ cost p ≤ threshold ∧
      ∀ a, compliant a → cost a ≤ threshold → benefit a ≤ benefit p := by
  refine ⟨hp.1, hp.2, ?_⟩
  intro a ha hc
  by_contra h
  have hbetter : benefit p < benefit a := by omega
  have hcost := qmin a ha hbetter
  omega

/-- The rank-only counterexample: equal relative benefit and cost ranks,
    yet crossing the threshold removes the previous optimum. -/
theorem budget_crossing_counterexample :
    (5 : Int) ≤ 5 ∧ (4 : Int) < 5 ∧ (4 : Int) < 6 ∧
      (9 : Int) > 8 ∧ ¬ ((6 : Int) ≤ 5) ∧ (4 : Int) ≤ 5 := by
  omega

#print axioms lower_rank_gap
#print axioms bounded_rank_gap
#print axioms repair_lower_bound
#print axioms replication_lower_bound
#print axioms residual_challenger_sound
#print axioms transport_optimum
#print axioms cheapest_challenger_sound
#print axioms budget_crossing_counterexample

end MathCan.RankBoxCertificate
