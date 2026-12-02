import Lean

/-! Draft: policy-indexed observational quotients, independent of the finite graph.
    Requires Lean replay; no claims of kernel verification yet. -/
namespace PlatoPolicy

variable {S A O : Type}

def run (step : S → A → S) : S → List A → S
  | s, [] => s
  | s, a :: w => run step (step s a) w

def Agrees (step : S → A → S) (obs : S → O) (P : A → Prop) (s t : S) : Prop :=
  ∀ w : List A, (∀ a ∈ w, P a) → obs (run step s w) = obs (run step t w)

def policySetoid (step : S → A → S) (obs : S → O) (P : A → Prop) : Setoid S where
  r := Agrees step obs P
  iseqv := {
    refl := fun _ _ _ => rfl
    symm := fun h w hw => (h w hw).symm
    trans := fun h₁ h₂ w hw => (h₁ w hw).trans (h₂ w hw)
  }

theorem observation_respects (step : S → A → S) (obs : S → O) (P : A → Prop)
    {s t : S} (h : Agrees step obs P s t) : obs s = obs t := by
  simpa [run] using h [] (by simp)

theorem step_respects (step : S → A → S) (obs : S → O) (P : A → Prop)
    {s t : S} {a : A} (ha : P a) (h : Agrees step obs P s t) :
    Agrees step obs P (step s a) (step t a) := by
  intro w hw
  have hword : ∀ b ∈ a :: w, P b := by
    intro b hb
    rcases List.mem_cons.mp hb with heq | hmem
    · subst b
      exact ha
    · exact hw b hmem
  exact h (a :: w) hword

def PolicyQ (step : S → A → S) (obs : S → O) (P : A → Prop) :=
  Quotient (policySetoid step obs P)

def project (step : S → A → S) (obs : S → O) {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : PolicyQ step obs Q → PolicyQ step obs P :=
  Quotient.lift (fun s => Quotient.mk (policySetoid step obs P) s) (by
    intro s t hst
    apply Quotient.sound
    change Agrees step obs P s t
    change Agrees step obs Q s t at hst
    intro w hw
    exact hst w (fun a ha => h a (hw a ha)))

theorem project_surjective (step : S → A → S) (obs : S → O) {P Q : A → Prop}
    (h : ∀ a, P a → Q a) (x : PolicyQ step obs P) :
    ∃ y : PolicyQ step obs Q, project step obs h y = x := by
  refine Quotient.inductionOn x ?_
  intro s
  exact ⟨Quotient.mk (policySetoid step obs Q) s, rfl⟩

theorem project_compose (step : S → A → S) (obs : S → O) {P Q R : A → Prop}
    (hPQ : ∀ a, P a → Q a) (hQR : ∀ a, Q a → R a)
    (x : PolicyQ step obs R) :
    project step obs hPQ (project step obs hQR x) =
      project step obs (fun a ha => hQR a (hPQ a ha)) x := by
  refine Quotient.inductionOn x ?_
  intro s
  rfl

/-- Two distinct fine states in a projection fiber rule out a total decoder
    that recovers every fine state from the coarse state alone. -/
theorem ambiguous_no_decoder {Fine Coarse : Type} (f : Fine → Coarse)
    {x y : Fine} (hne : x ≠ y) (hsame : f x = f y) :
    ¬ ∃ recover : Coarse → Fine, ∀ z, recover (f z) = z := by
  rintro ⟨recover, h⟩
  apply hne
  calc
    x = recover (f x) := (h x).symm
    _ = recover (f y) := congrArg recover hsame
    _ = y := h y

end PlatoPolicy
