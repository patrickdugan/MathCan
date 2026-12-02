import Init

/-!
# Continuation horizon and autonomous recurrent quotients (BPD-INFER-06C)

An Init-only structural extension of ObservableQuotient and
DeferredObservability. Finite observation sufficiency, fiber stability,
and all-future observability are separate properties. The linear rank
corollary is stated in the companion note; it is not formalized here.
-/

universe u v w

namespace MathCan.ContinuationHorizon

def iterate {X : Type u} (step : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => iterate step n (step x)

def TraceEq {X : Type u} {O : Type v} (step : X → X)
    (obs : X → O) (H : Nat) (x y : X) : Prop :=
  ∀ j : Nat, j ≤ H → obs (iterate step j x) = obs (iterate step j y)

theorem trace_refl {X : Type u} {O : Type v}
    (step : X → X) (obs : X → O) (H : Nat) (x : X) :
    TraceEq step obs H x x := by
  intro j hj
  rfl

theorem trace_mono {X : Type u} {O : Type v}
    (step : X → X) (obs : X → O) {H J : Nat} (hJ : J ≤ H)
    {x y : X} (h : TraceEq step obs H x y) :
    TraceEq step obs J x y := by
  intro j hj
  exact h j (Nat.le_trans hj hJ)

theorem trace_succ_iff {X : Type u} {O : Type v}
    (step : X → X) (obs : X → O) (H : Nat) (x y : X) :
    TraceEq step obs (H + 1) x y ↔
      obs x = obs y ∧ TraceEq step obs H (step x) (step y) := by
  constructor
  · intro h
    constructor
    · exact h 0 (Nat.zero_le _)
    · intro j hj
      exact h (j + 1) (Nat.succ_le_succ hj)
  · intro h j hj
    cases j with
    | zero => exact h.1
    | succ j => exact h.2 j (Nat.le_of_succ_le_succ hj)

def HorizonStable {X : Type u} {O : Type v}
    (step : X → X) (obs : X → O) (H : Nat) : Prop :=
  ∀ x y, TraceEq step obs H x y → TraceEq step obs (H + 1) x y

def TraceCompatible {X : Type u} {O : Type v}
    (step : X → X) (obs : X → O) (H : Nat) : Prop :=
  ∀ x y, TraceEq step obs H x y → TraceEq step obs H (step x) (step y)

theorem stability_iff_compatibility {X : Type u} {O : Type v}
    (step : X → X) (obs : X → O) (H : Nat) :
    HorizonStable step obs H ↔ TraceCompatible step obs H := by
  constructor
  · intro hs x y h
    exact ((trace_succ_iff step obs H x y).mp (hs x y h)).2
  · intro hc x y h
    exact (trace_succ_iff step obs H x y).mpr
      ⟨h 0 (Nat.zero_le H), hc x y h⟩

theorem compatible_all_future {X : Type u} {O : Type v}
    (step : X → X) (obs : X → O) (H : Nat)
    (hc : TraceCompatible step obs H) (x y : X)
    (h : TraceEq step obs H x y) (n : Nat) :
    obs (iterate step n x) = obs (iterate step n y) := by
  induction n generalizing x y with
  | zero => exact h 0 (Nat.zero_le H)
  | succ n ih => exact ih (step x) (step y) (hc x y h)

theorem stable_all_horizons {X : Type u} {O : Type v}
    (step : X → X) (obs : X → O) (H : Nat)
    (hs : HorizonStable step obs H) (x y : X)
    (h : TraceEq step obs H x y) (J : Nat) :
    TraceEq step obs J x y := by
  intro j hj
  exact compatible_all_future step obs H
    ((stability_iff_compatibility step obs H).mp hs) x y h j

/-- An encoder may determine bounded future readouts without determining
its own next encoded state. Surjectivity only supplies a total decoder. -/
theorem decoder_iff_sufficiency {X : Type u} {O : Type v} {Y : Type w}
    (step : X → X) (obs : X → O) (enc : X → Y) (H : Nat)
    (surj : Function.Surjective enc) :
    (∃ dec : Y → Nat → O, ∀ x j, j ≤ H →
      dec (enc x) j = obs (iterate step j x)) ↔
      (∀ x y, enc x = enc y → TraceEq step obs H x y) := by
  constructor
  · rintro ⟨dec, hd⟩ x y he j hj
    calc
      obs (iterate step j x) = dec (enc x) j := (hd x j hj).symm
      _ = dec (enc y) j := congrArg (fun e => dec e j) he
      _ = obs (iterate step j y) := hd y j hj
  · intro hf
    classical
    let sec : Y → X := fun y => Classical.choose (surj y)
    have hsec (y : Y) : enc (sec y) = y := Classical.choose_spec (surj y)
    refine ⟨fun e j => obs (iterate step j (sec e)), ?_⟩
    intro x j hj
    exact hf (sec (enc x)) x (hsec (enc x)) j hj

/-- When the encoder fibers are exactly the horizon equivalence classes,
one-step stability gives an autonomous encoded recurrence. -/
theorem autonomous_factor_of_stability {X : Type u} {O : Type v} {Y : Type w}
    (step : X → X) (obs : X → O) (enc : X → Y) (H : Nat)
    (surj : Function.Surjective enc)
    (fib : ∀ x y, enc x = enc y ↔ TraceEq step obs H x y)
    (hs : HorizonStable step obs H) :
    ∃ next : Y → Y, ∀ x, next (enc x) = enc (step x) := by
  classical
  let sec : Y → X := fun y => Classical.choose (surj y)
  have hsec (y : Y) : enc (sec y) = y := Classical.choose_spec (surj y)
  have hc := (stability_iff_compatibility step obs H).mp hs
  refine ⟨fun e => enc (step (sec e)), ?_⟩
  intro x
  apply (fib (step (sec (enc x))) (step x)).mpr
  exact hc (sec (enc x)) x ((fib (sec (enc x)) x).mp (hsec (enc x)))

def swap (x : Nat × Nat) : Nat × Nat := (x.2, x.1)
def first (x : Nat × Nat) : Nat := x.1

theorem present_sufficiency_can_fail_stability :
    TraceEq swap first 0 (0, 0) (0, 1) ∧
      ¬ TraceEq swap first 1 (0, 0) (0, 1) := by
  constructor
  · intro j hj
    have hz : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    rfl
  · intro h
    have hbad : (0 : Nat) = 1 := h 1 (Nat.le_refl 1)
    exact (by decide : (0 : Nat) ≠ 1) hbad

#print axioms trace_refl
#print axioms trace_mono
#print axioms trace_succ_iff
#print axioms stability_iff_compatibility
#print axioms compatible_all_future
#print axioms stable_all_horizons
#print axioms decoder_iff_sufficiency
#print axioms autonomous_factor_of_stability
#print axioms present_sufficiency_can_fail_stability

end MathCan.ContinuationHorizon
