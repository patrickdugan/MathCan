import Init

/-!
# GLN Local Gates, Disjoint Commutation & Swap-Decomposition Equivariance (`Init`-only)

Extrapolates:
- `constantterm/gln`: `GaussianModel/Foundations/ChargedBits/Defs.lean` (`IsGate`),
- `GaussianModel/Foundations/Assembly/GatesAndCharges.lean` (`isGate_inv`, `perm_graph`),
- `GaussianModel/Foundations/ChargedBits/ChargeProjections.lean`
  (`isGate_mono`, `isGate_mul`, `mul_comm_of_isGate_of_disjoint`, `bits`,
   `isGate_bits`, `isGate_conj_bits`),
- `GaussianModel/Foundations/ChargedBits/Automorphisms.lean` (`exists_swaps`),
- `GaussianModel/Foundations/Defs/FactorExchange.lean` (`Class.HasSwaps`).

All permutation group structure, local gate closure (`id`, `inv`, `comp`,
disjoint commutation, site-permutation conjugation), swap-decomposition
induction, and concrete finite-site CNOT / Toffoli / SWAP gate witnesses are
proved in pure `Init`-only Lean 4.35.0.
-/

namespace MathCan.GLNGatesAndSwaps

/-- Explicit self-contained bijection (`Perm α`) in pure `Init`. -/
structure Perm (α : Type) where
  toFun : α → α
  invFun : α → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

variable {α : Type}

theorem ext {f g : Perm α} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have hto : f.toFun = g.toFun := funext h
  have hinv : f.invFun = g.invFun := funext fun y => by
    have h1 := f.left_inv (g.invFun y)
    rw [h (g.invFun y), g.right_inv y] at h1
    exact h1
  cases f; cases g
  simp only [mk.injEq]
  exact ⟨hto, hinv⟩

/-- Identity permutation. -/
def id : Perm α where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inverse permutation. -/
def symm (f : Perm α) : Perm α where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

/-- Composition `(f.comp g).toFun x = f.toFun (g.toFun x)`. -/
def comp (f g : Perm α) : Perm α where
  toFun x := f.toFun (g.toFun x)
  invFun x := g.invFun (f.invFun x)
  left_inv x := by rw [f.left_inv, g.left_inv]
  right_inv x := by rw [g.right_inv, f.right_inv]

theorem injective (f : Perm α) {x y : α} (h : f.toFun x = f.toFun y) : x = y := by
  have := congrArg f.invFun h
  rw [f.left_inv, f.left_inv] at this
  exact this

theorem inv_injective (f : Perm α) {x y : α} (h : f.invFun x = f.invFun y) : x = y := by
  have := congrArg f.toFun h
  rw [f.right_inv, f.right_inv] at this
  exact this

theorem comp_assoc (f g h : Perm α) : (f.comp g).comp h = f.comp (g.comp h) :=
  ext fun _ => rfl

theorem id_comp (f : Perm α) : Perm.id.comp f = f :=
  ext fun _ => rfl

theorem comp_id (f : Perm α) : f.comp Perm.id = f :=
  ext fun _ => rfl

theorem comp_symm (f : Perm α) : f.comp f.symm = Perm.id :=
  ext fun x => f.right_inv x

theorem symm_comp (f : Perm α) : f.symm.comp f = Perm.id :=
  ext fun x => f.left_inv x

theorem symm_symm (f : Perm α) : f.symm.symm = f :=
  ext fun _ => rfl

theorem symm_comp_rev (f g : Perm α) : (f.comp g).symm = g.symm.comp f.symm :=
  ext fun _ => rfl

/-- Transposition swapping `a` and `b` and fixing all other elements. -/
def swap [DecidableEq α] (a b : α) : Perm α where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := by
    by_cases h1 : x = a
    · subst h1
      by_cases hab : b = x <;> simp [hab]
    · by_cases h2 : x = b
      · subst h2
        simp [h1]
      · simp [h1, h2]
  right_inv x := by
    by_cases h1 : x = a
    · subst h1
      by_cases hab : b = x <;> simp [hab]
    · by_cases h2 : x = b
      · subst h2
        simp [h1]
      · simp [h1, h2]

theorem swap_apply_left [DecidableEq α] (a b : α) : (swap a b).toFun a = b := by
  simp [swap]

theorem swap_apply_right [DecidableEq α] (a b : α) : (swap a b).toFun b = a := by
  by_cases h : b = a
  · subst h; simp [swap]
  · simp [swap, h]

theorem swap_apply_of_ne [DecidableEq α] {a b x : α} (ha : x ≠ a) (hb : x ≠ b) :
    (swap a b).toFun x = x := by
  simp [swap, ha, hb]

theorem swap_symm [DecidableEq α] (a b : α) : (swap a b).symm = swap a b :=
  ext fun _ => rfl

theorem swap_comp_swap [DecidableEq α] (a b : α) : (swap a b).comp (swap a b) = Perm.id :=
  comp_symm (swap a b)

theorem swap_self [DecidableEq α] (a : α) : swap a a = Perm.id :=
  ext fun x => by
    by_cases h : x = a
    · subst h; simp [swap, Perm.id]
    · simp [swap, Perm.id, h]

end Perm

/-!
## Local Gates (`IsGate`) on `Site → Bool`
-/

/-- Local gate supported on a finite site list `I : List Site`,
matching `GaussianFoundations.IsGate` (`ChargedBits/Defs.lean` lines 10–12):
- `writes`: leaves every bit outside `I` unchanged;
- `reads`: output bits on `I` depend only on input bits on `I`. -/
structure IsGate {Site : Type} (I : List Site) (γ : Perm (Site → Bool)) : Prop where
  writes : ∀ (x : Site → Bool) (b : Site), b ∉ I → γ.toFun x b = x b
  reads : ∀ (x y : Site → Bool),
    (∀ b, b ∈ I → x b = y b) → ∀ b, b ∈ I → γ.toFun x b = γ.toFun y b

/-- Piecewise state splice on a finite site list `I`: agrees with `u` on `I` and `v` outside `I`. -/
def piecewise {Site : Type} [DecidableEq Site] (I : List Site) (u v : Site → Bool) : Site → Bool :=
  fun b => if b ∈ I then u b else v b

/-- The identity permutation is a gate on every support list `I`. -/
theorem isGate_id {Site : Type} (I : List Site) : IsGate I Perm.id :=
  ⟨fun _ _ _ => rfl, fun _ _ h b hb => h b hb⟩

/-- Support monotonicity for local gates (`ChargeProjections.lean` line 11). -/
theorem isGate_mono {Site : Type} [DecidableEq Site] {I J : List Site} {γ : Perm (Site → Bool)}
    (hSub : ∀ s, s ∈ I → s ∈ J) (h : IsGate I γ) : IsGate J γ := by
  refine ⟨fun x b hb => h.writes x b (fun hi => hb (hSub b hi)), ?_⟩
  intro x y hxy b hb
  by_cases hi : b ∈ I
  · exact h.reads x y (fun s hs => hxy s (hSub s hs)) b hi
  · rw [h.writes x b hi, h.writes y b hi, hxy b hb]

/-- **Gate inversion closure (`isGate_inv`)**, directly extrapolating
`GaussianModel/Foundations/Assembly/GatesAndCharges.lean` lines 9–14 via
piecewise state splicing! -/
theorem isGate_inv {Site : Type} [DecidableEq Site] {I : List Site} {γ : Perm (Site → Bool)}
    (h : IsGate I γ) : IsGate I γ.symm := by
  refine ⟨?_, ?_⟩
  · intro x b hb
    have hw := h.writes (γ.symm.toFun x) b hb
    have hr := congrFun (γ.right_inv x) b
    change γ.toFun (γ.symm.toFun x) b = x b at hr
    rw [hw] at hr
    exact hr
  · intro x y hxy b hb
    let z : Site → Bool := piecewise I (γ.symm.toFun x) y
    have hγz : γ.toFun z = y := funext fun s => by
      by_cases hs : s ∈ I
      · have hread : γ.toFun z s = γ.toFun (γ.symm.toFun x) s := by
          apply h.reads z (γ.symm.toFun x)
          · intro a ha; simp [z, piecewise, ha]
          · exact hs
        have hright : γ.toFun (γ.symm.toFun x) s = x s := congrFun (γ.right_inv x) s
        rw [hread, hright, hxy s hs]
      · rw [h.writes z s hs]
        simp [z, piecewise, hs]
    have hz_eq : γ.symm.toFun y = z := by
      have htmp := congrArg γ.invFun hγz
      rw [γ.left_inv z] at htmp
      exact htmp.symm
    have hval := congrFun hz_eq b
    rw [hval]
    simp [z, piecewise, hb]

/-- **Gate composition closure (`isGate_comp`)** (`ChargeProjections.lean` line 14). -/
theorem isGate_comp {Site : Type} {I : List Site} {γ δ : Perm (Site → Bool)}
    (hγ : IsGate I γ) (hδ : IsGate I δ) : IsGate I (γ.comp δ) := by
  refine ⟨?_, ?_⟩
  · intro x b hb
    change γ.toFun (δ.toFun x) b = x b
    rw [hγ.writes (δ.toFun x) b hb, hδ.writes x b hb]
  · intro x y hxy b hb
    change γ.toFun (δ.toFun x) b = γ.toFun (δ.toFun y) b
    exact hγ.reads (δ.toFun x) (δ.toFun y) (hδ.reads x y hxy) b hb

/-- **Disjointly supported gates commute (`isGate_disjoint_comm`)**, directly extrapolating
`mul_comm_of_isGate_of_disjoint` (`ChargeProjections.lean` lines 17–23). -/
theorem isGate_disjoint_comm {Site : Type} [DecidableEq Site]
    {I J : List Site} {γ δ : Perm (Site → Bool)}
    (hDisj : ∀ s, s ∈ I → s ∉ J)
    (hγ : IsGate I γ) (hδ : IsGate J δ) :
    γ.comp δ = δ.comp γ := by
  have hDisjSym : ∀ s, s ∈ J → s ∉ I := fun s hsJ hsI => hDisj s hsI hsJ
  have hOnLeft : ∀ (A B : List Site) (f g : Perm (Site → Bool)),
      (∀ s, s ∈ A → s ∉ B) → IsGate A f → IsGate B g →
      ∀ x b, b ∈ A → f.toFun (g.toFun x) b = g.toFun (f.toFun x) b := by
    intro A B f g hAB hf hg x b hbA
    have hread : f.toFun (g.toFun x) b = f.toFun x b :=
      hf.reads (g.toFun x) x (fun s hsA => hg.writes x s (hAB s hsA)) b hbA
    have hwrite : g.toFun (f.toFun x) b = f.toFun x b :=
      hg.writes (f.toFun x) b (hAB b hbA)
    rw [hread, hwrite]
  apply Perm.ext
  intro x
  apply funext
  intro b
  change γ.toFun (δ.toFun x) b = δ.toFun (γ.toFun x) b
  by_cases hi : b ∈ I
  · exact hOnLeft I J γ δ hDisj hγ hδ x b hi
  · by_cases hj : b ∈ J
    · exact (hOnLeft J I δ γ hDisjSym hδ hγ x b hj).symm
    · rw [hγ.writes (δ.toFun x) b hi, hδ.writes x b hj,
          hδ.writes (γ.toFun x) b hj, hγ.writes x b hi]

/-!
## Site-Permutation Action (`bits`) and Gate Conjugation (`isGate_conj_perm`)
-/

/-- Action of a site permutation `g : Perm Site` on bit configurations `Site → Bool`:
`(bits g).toFun x b = x (g.invFun b)`, matching `ChargeProjections.lean` lines 25–27. -/
def bits {Site : Type} (g : Perm Site) : Perm (Site → Bool) where
  toFun x b := x (g.invFun b)
  invFun x b := x (g.toFun b)
  left_inv x := funext fun b => congrArg x (g.left_inv b)
  right_inv x := funext fun b => congrArg x (g.right_inv b)

theorem bits_id {Site : Type} : bits (Perm.id : Perm Site) = Perm.id :=
  Perm.ext fun _ => rfl

theorem bits_comp {Site : Type} (g h : Perm Site) :
    bits (g.comp h) = (bits g).comp (bits h) :=
  Perm.ext fun _ => rfl

theorem bits_symm {Site : Type} (g : Perm Site) :
    bits g.symm = (bits g).symm :=
  Perm.ext fun _ => rfl

/-- Any site permutation supported on `I` induces a local gate via `bits`
(`isGate_bits`, `ChargeProjections.lean` lines 29–30). -/
theorem isGate_bits {Site : Type} [DecidableEq Site] {I : List Site} {g : Perm Site}
    (hFix : ∀ s, s ∉ I → g.toFun s = s) : IsGate I (bits g) := by
  refine ⟨?_, ?_⟩
  · intro x b hb
    change x (g.invFun b) = x b
    have hinv : g.invFun b = b := by
      apply g.injective
      rw [g.right_inv b, hFix b hb]
    rw [hinv]
  · intro x y hxy b hb
    change x (g.invFun b) = y (g.invFun b)
    have hmem : g.invFun b ∈ I := by
      by_cases h : g.invFun b ∈ I
      · exact h
      · exfalso
        have hfx := hFix (g.invFun b) h
        rw [g.right_inv b] at hfx
        have hnb : b ∉ I := hfx ▸ h
        exact hnb hb
    exact hxy (g.invFun b) hmem

/-- **Gate conjugation by a site permutation (`isGate_conj_perm`)**,
directly extrapolating `isGate_conj_bits` (`ChargeProjections.lean` lines 32–34):
conjugating a gate supported on `I` by `bits g` yields a gate supported on `I.map g.toFun`. -/
theorem isGate_conj_perm {Site : Type} {I : List Site} {γ : Perm (Site → Bool)}
    (h : IsGate I γ) (g : Perm Site) :
    IsGate (I.map g.toFun) ((bits g).comp (γ.comp (bits g).symm)) := by
  refine ⟨?_, ?_⟩
  · intro x b hb
    change γ.toFun (fun a => x (g.toFun a)) (g.invFun b) = x b
    have hnot : g.invFun b ∉ I := by
      intro hmem
      apply hb
      exact List.mem_map.mpr ⟨g.invFun b, hmem, g.right_inv b⟩
    rw [h.writes (fun a => x (g.toFun a)) (g.invFun b) hnot, g.right_inv b]
  · intro x y hxy b hb
    change γ.toFun (fun a => x (g.toFun a)) (g.invFun b) =
           γ.toFun (fun a => y (g.toFun a)) (g.invFun b)
    obtain ⟨a, haI, hab⟩ := List.mem_map.mp hb
    have hinv_mem : g.invFun b ∈ I := by
      rw [← hab, g.left_inv a]
      exact haI
    apply h.reads (fun s => x (g.toFun s)) (fun s => y (g.toFun s))
    · intro s hsI
      exact hxy (g.toFun s) (List.mem_map.mpr ⟨s, hsI, rfl⟩)
    · exact hinv_mem

/-!
## Swap Decomposition (`exists_swaps`) & Swap-Equivariance Induction
-/

/-- **Finite-support transposition decomposition (`exists_swaps`)**, directly extrapolating
`GaussianModel/Foundations/ChargedBits/Automorphisms.lean` lines 80–90:
any predicate `P : Perm Site → Prop` holding on `Perm.id` and closed under left-multiplying
by transpositions of `g`-moved sites contains a permutation `h` agreeing with `g` on all
of `I` and on every fixed point of `g`. -/
theorem exists_swaps {Site : Type} [DecidableEq Site]
    (g : Perm Site) (P : Perm Site → Prop)
    (hOne : P Perm.id)
    (hMul : ∀ s t h, g.toFun s ≠ s → g.toFun t ≠ t → P h → P ((Perm.swap s t).comp h)) :
    ∀ (I : List Site), ∃ h : Perm Site, P h ∧ ∀ s, (s ∈ I ∨ g.toFun s = s) → h.toFun s = g.toFun s
  | [] => ⟨Perm.id, hOne, fun s hs => by
      rcases hs with hmem | hfix
      · cases hmem
      · exact hfix.symm⟩
  | a :: I => by
      obtain ⟨h, hP, hAgree⟩ := exists_swaps g P hOne hMul I
      by_cases hEq : h.toFun a = g.toFun a
      · refine ⟨h, hP, fun s hs => ?_⟩
        rcases hs with hmem | hfix
        · rcases List.mem_cons.mp hmem with rfl | htail
          · exact hEq
          · exact hAgree s (Or.inl htail)
        · exact hAgree s (Or.inr hfix)
      · have hga_ne : g.toFun a ≠ a := by
          intro hfix
          exact hEq (hAgree a (Or.inr hfix))
        have hga_moved : g.toFun (g.toFun a) ≠ g.toFun a := by
          intro heq
          exact hga_ne (g.injective heq)
        have hha_moved : g.toFun (h.toFun a) ≠ h.toFun a := by
          intro hfix
          have h1 : h.toFun (h.toFun a) = g.toFun (h.toFun a) := hAgree (h.toFun a) (Or.inr hfix)
          rw [hfix] at h1
          have h2 : h.toFun a = a := h.injective h1
          rw [h2] at hfix
          exact hga_ne hfix
        refine ⟨(Perm.swap (h.toFun a) (g.toFun a)).comp h,
                hMul (h.toFun a) (g.toFun a) h hha_moved hga_moved hP, ?_⟩
        intro s hs
        change (Perm.swap (h.toFun a) (g.toFun a)).toFun (h.toFun s) = g.toFun s
        rcases hs with hmem | hfix
        · rcases List.mem_cons.mp hmem with rfl | htail
          · exact Perm.swap_apply_left (h.toFun s) (g.toFun s)
          · have hhs : h.toFun s = g.toFun s := hAgree s (Or.inl htail)
            have hne1 : h.toFun s ≠ h.toFun a := by
              intro eq1
              have hsa : s = a := h.injective eq1
              rw [hsa] at hhs
              exact hEq hhs
            have hne2 : h.toFun s ≠ g.toFun a := by
              intro eq2
              rw [hhs] at eq2
              have hsa : s = a := g.injective eq2
              rw [hsa] at hhs
              exact hEq hhs
            rw [Perm.swap_apply_of_ne hne1 hne2, hhs]
        · have hhs : h.toFun s = g.toFun s := hAgree s (Or.inr hfix)
          have hne1 : h.toFun s ≠ h.toFun a := by
            intro eq1
            have hsa : s = a := h.injective eq1
            rw [hsa] at hhs
            exact hEq hhs
          have hne2 : h.toFun s ≠ g.toFun a := by
            intro eq2
            rw [hhs] at eq2
            have hsa : s = a := g.injective eq2
            rw [hsa] at hhs
            exact hEq hhs
          rw [Perm.swap_apply_of_ne hne1 hne2, hhs]

/-- **Swap-decomposition equivariance theorem**, extrapolating the inductive engine
of `Action.perm_graph` (`GatesAndCharges.lean` lines 34–51):
if a group action `act : Perm Site → Obj → Obj` respects finite support (`on_congr`)
and a gate-graph constructor `graph : Perm (Site → Bool) → Obj` is equivariant under
every single transposition `Perm.swap a b`, then `graph` is equivariant under EVERY
site permutation `g : Perm Site`! -/
theorem swap_decomp_equivariance {Site Obj : Type} [DecidableEq Site]
    (act : Perm Site → Obj → Obj)
    (graph : Perm (Site → Bool) → Obj)
    (act_id : ∀ X, act Perm.id X = X)
    (act_comp : ∀ g h X, act (g.comp h) X = act g (act h X))
    (I : List Site) (γ : Perm (Site → Bool))
    (hγ : IsGate I γ)
    (on_congr : ∀ g k, (∀ s, s ∈ I → k.toFun s = g.toFun s) →
      act k (graph γ) = act g (graph γ))
    (hSwapEquiv : ∀ (a b : Site) (J : List Site) (δ : Perm (Site → Bool)),
      IsGate J δ →
      act (Perm.swap a b) (graph δ) =
        graph ((bits (Perm.swap a b)).comp (δ.comp (bits (Perm.swap a b)).symm)))
    (g : Perm Site) :
    act g (graph γ) = graph ((bits g).comp (γ.comp (bits g).symm)) := by
  let P : Perm Site → Prop := fun k =>
    act k (graph γ) = graph ((bits k).comp (γ.comp (bits k).symm))
  have hOne : P Perm.id := by
    dsimp [P]
    rw [act_id, bits_id, Perm.id_comp]
    change graph γ = graph (γ.comp Perm.id)
    rw [Perm.comp_id]
  have hMul : ∀ s t k, g.toFun s ≠ s → g.toFun t ≠ t → P k → P ((Perm.swap s t).comp k) := by
    intro s t k _ _ hk
    dsimp [P] at hk ⊢
    rw [act_comp, hk]
    have hGateK : IsGate (I.map k.toFun) ((bits k).comp (γ.comp (bits k).symm)) :=
      isGate_conj_perm hγ k
    rw [hSwapEquiv s t (I.map k.toFun) _ hGateK]
    rfl
  obtain ⟨k, hPk, hAgree⟩ := exists_swaps g P hOne hMul I
  have hActEq : act k (graph γ) = act g (graph γ) :=
    on_congr g k (fun s hs => hAgree s (Or.inl hs))
  have hGateEq :
      (bits k).comp (γ.comp (bits k).symm) = (bits g).comp (γ.comp (bits g).symm) := by
    apply Perm.ext
    intro x
    apply funext
    intro b
    -- Write b = g.toFun s for s = g.invFun b
    let s := g.invFun b
    have hbs : g.toFun s = b := g.right_inv b
    rw [← hbs]
    change γ.toFun (fun a => x (k.toFun a)) (k.invFun (g.toFun s)) =
           γ.toFun (fun a => x (g.toFun a)) (g.invFun (g.toFun s))
    rw [g.left_inv s]
    by_cases hsI : s ∈ I
    · have hks : k.toFun s = g.toFun s := hAgree s (Or.inl hsI)
      rw [← hks, k.left_inv s]
      exact hγ.reads (fun a => x (k.toFun a)) (fun a => x (g.toFun a))
        (fun a ha => congrArg x (hAgree a (Or.inl ha))) s hsI
    · have hkinv_not : k.invFun (g.toFun s) ∉ I := by
        intro hmem
        have h1 := hAgree (k.invFun (g.toFun s)) (Or.inl hmem)
        rw [k.right_inv (g.toFun s)] at h1
        have h2 : k.invFun (g.toFun s) = s := g.injective h1.symm
        rw [h2] at hmem
        exact hsI hmem
      rw [hγ.writes _ _ hkinv_not, hγ.writes _ _ hsI, k.right_inv (g.toFun s)]
  rw [← hActEq, hPk, hGateEq]

/-- Abstract `HasSwaps` property distilling `GaussianFoundations.Class.HasSwaps`
(`Defs/FactorExchange.lean` lines 6–9) in a discrete state-graph model. -/
def AbstractHasSwaps {Site : Type} (P : Perm (Site → Bool) → Prop) : Prop :=
  ∀ (g : Perm Site) (R : List Site), (∀ s, s ∈ R → g.toFun s = s) →
    ∃ θ : Perm (Site → Bool),
      P θ ∧ (∀ x b, b ∈ R → θ.toFun x b = x b) ∧ ∀ x b, θ.toFun x b = x (g.invFun b)

/-- Every permutation class containing `bits g` for `R`-fixing `g` satisfies `AbstractHasSwaps`. -/
theorem hasSwaps_of_bits {Site : Type}
    (P : Perm (Site → Bool) → Prop)
    (hBits : ∀ g : Perm Site, P (bits g)) :
    AbstractHasSwaps P := by
  intro g R hFix
  refine ⟨bits g, hBits g, ?_, fun _ _ => rfl⟩
  intro x b hb
  change x (g.invFun b) = x b
  have hinv : g.invFun b = b := by
    apply g.injective
    rw [g.right_inv b, hFix b hb]
  rw [hinv]

/-!
## Concrete Finite-Site Gate Witnesses on `Fin 4` (CNOT, Toffoli, SWAP)
-/

section FiniteGateWitnesses

/-- CNOT gate on `Fin 4 → Bool` with control site `0` and target site `1`. -/
def cnot4 : Perm (Fin 4 → Bool) where
  toFun x i := if i = 1 then Bool.xor (x 0) (x 1) else x i
  invFun x i := if i = 1 then Bool.xor (x 0) (x 1) else x i
  left_inv x := funext fun i => by
    by_cases h : i = 1
    · subst h
      have h01 : (0 : Fin 4) ≠ 1 := by decide
      simp [h01]
    · simp [h]
  right_inv x := funext fun i => by
    by_cases h : i = 1
    · subst h
      have h01 : (0 : Fin 4) ≠ 1 := by decide
      simp [h01]
    · simp [h]

/-- Toffoli (CCNOT) gate on `Fin 4 → Bool` with controls `0, 1` and target `2`. -/
def toffoli4 : Perm (Fin 4 → Bool) where
  toFun x i := if i = 2 then Bool.xor (x 0 && x 1) (x 2) else x i
  invFun x i := if i = 2 then Bool.xor (x 0 && x 1) (x 2) else x i
  left_inv x := funext fun i => by
    by_cases h : i = 2
    · subst h
      have h02 : (0 : Fin 4) ≠ 2 := by decide
      have h12 : (1 : Fin 4) ≠ 2 := by decide
      simp [h02, h12]
    · simp [h]
  right_inv x := funext fun i => by
    by_cases h : i = 2
    · subst h
      have h02 : (0 : Fin 4) ≠ 2 := by decide
      have h12 : (1 : Fin 4) ≠ 2 := by decide
      simp [h02, h12]
    · simp [h]

/-- Bit-SWAP gate on sites `2` and `3` of `Fin 4 → Bool`. -/
def swap23 : Perm (Fin 4 → Bool) :=
  bits (Perm.swap (2 : Fin 4) (3 : Fin 4))

theorem cnot4_isGate : IsGate [(0 : Fin 4), 1] cnot4 := by
  refine ⟨?_, ?_⟩
  · intro x b hb
    have h1 : b ≠ 1 := fun heq => hb (by simp [heq])
    simp [cnot4, h1]
  · intro x y hxy b hb
    have h0 : x 0 = y 0 := hxy 0 (by decide)
    have h1 : x 1 = y 1 := hxy 1 (by decide)
    by_cases hb1 : b = 1
    · subst hb1; simp [cnot4, h0, h1]
    · simp [cnot4, hb1, hxy b hb]

theorem cnot4_involution : cnot4.comp cnot4 = Perm.id :=
  Perm.comp_symm cnot4

theorem toffoli4_isGate : IsGate [(0 : Fin 4), 1, 2] toffoli4 := by
  refine ⟨?_, ?_⟩
  · intro x b hb
    have h2 : b ≠ 2 := fun heq => hb (by simp [heq])
    simp [toffoli4, h2]
  · intro x y hxy b hb
    have h0 : x 0 = y 0 := hxy 0 (by decide)
    have h1 : x 1 = y 1 := hxy 1 (by decide)
    have h2 : x 2 = y 2 := hxy 2 (by decide)
    by_cases hb2 : b = 2
    · subst hb2; simp [toffoli4, h0, h1, h2]
    · simp [toffoli4, hb2, hxy b hb]

theorem toffoli4_involution : toffoli4.comp toffoli4 = Perm.id :=
  Perm.comp_symm toffoli4

theorem swap23_isGate : IsGate [(2 : Fin 4), 3] swap23 := by
  apply isGate_bits
  intro s hs
  have h2 : s ≠ 2 := fun heq => hs (by simp [heq])
  have h3 : s ≠ 3 := fun heq => hs (by simp [heq])
  exact Perm.swap_apply_of_ne h2 h3

/-- Disjointly supported concrete gates (`cnot4` on `[0, 1]` and `swap23` on `[2, 3]`) commute! -/
theorem cnot4_swap23_comm : cnot4.comp swap23 = swap23.comp cnot4 := by
  apply isGate_disjoint_comm (I := [(0 : Fin 4), 1]) (J := [(2 : Fin 4), 3])
  · intro s hsI hsJ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsI hsJ
    rcases hsI with rfl | rfl <;> rcases hsJ with h | h <;> cases h
  · exact cnot4_isGate
  · exact swap23_isGate

/-- Conjugating `cnot4` (on `[0, 1]`) by `Perm.swap 1 2` produces a local gate on `[0, 2]`. -/
theorem cnot4_conj_swap12_isGate :
    IsGate [(0 : Fin 4), 2]
      ((bits (Perm.swap (1 : Fin 4) 2)).comp (cnot4.comp (bits (Perm.swap (1 : Fin 4) 2)).symm)) := by
  have h := isGate_conj_perm cnot4_isGate (Perm.swap (1 : Fin 4) 2)
  have hlist : ([(0 : Fin 4), 1].map (Perm.swap (1 : Fin 4) 2).toFun) = [(0 : Fin 4), 2] := by
    decide
  rw [hlist] at h
  exact h

end FiniteGateWitnesses

#print axioms isGate_id
#print axioms isGate_mono
#print axioms isGate_inv
#print axioms isGate_comp
#print axioms isGate_disjoint_comm
#print axioms isGate_bits
#print axioms isGate_conj_perm
#print axioms exists_swaps
#print axioms swap_decomp_equivariance
#print axioms hasSwaps_of_bits
#print axioms cnot4_isGate
#print axioms toffoli4_isGate
#print axioms swap23_isGate
#print axioms cnot4_swap23_comm
#print axioms cnot4_conj_swap12_isGate

end MathCan.GLNGatesAndSwaps
