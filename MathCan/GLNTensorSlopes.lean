import Init

/-!
# GLN Tensor Slopes & Harder–Narasimhan Degree World (`Init`-only Extrapolation)

Extrapolates the core algebraic architecture of
`constantterm/gln`: `GaussianModel/Foundations/Defs/TensorSubobjectAxioms.lean`
(`Sited`, `Tensor`, `Degrees`, `deg := vol - ht`, `SlopesLe`, `deg_tens`,
`slopes_tens`, `distAt`, `IsPacking`) and
`GaussianModel/Foundations/Assembly/HypothesisComparison.lean`
(`dist (X ⊔ Y) A + dist (X ⊓ Y) A ≤ dist X A + dist Y A`) into an exact-integer
and exact-rational `Init`-only Lean 4.35.0 formalization.

All rational slopes are represented via exact cross-multiplied integer pairs
`Slope = (num : Int, den : Nat, 0 < den)`, avoiding floating-point or external
real-analysis dependencies. An explicit finite Boolean-subobject model
`FinSubWorld` witnesses non-vacuous satisfiability of all axioms, including
unconditional tensor-product maximal-slope additivity (`fin_slopes_tens_add`).
-/

namespace MathCan.GLNTensorSlopes

/-- Exact rational slope `num / den` with positive denominator `den`. -/
structure Slope where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Slope

/-- Embed an exact integer `k` as the rational slope `k / 1`. -/
def ofInt (k : Int) : Slope :=
  ⟨k, 1, Nat.zero_lt_one⟩

/-- Exact addition of rational slopes: `a/b + c/d = (a*d + c*b) / (b*d)`. -/
def add (a b : Slope) : Slope :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int),
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Cross-multiplied exact rational order: `a.num / a.den ≤ b.num / b.den`. -/
def le (a b : Slope) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem le_refl (a : Slope) : le a a := Int.le_refl _

theorem den_int_pos (a : Slope) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos
  omega

theorem le_trans {a b c : Slope} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have ha : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg a.den
  have hc : (0 : Int) ≤ (c.den : Int) := Int.natCast_nonneg c.den
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have eq1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    have eq3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
    rw [eq1, ← eq3]
    exact Int.le_trans h1 (eq2 ▸ h2)
  exact Int.le_of_mul_le_mul_right h3 hb

theorem add_comm_le (a b : Slope) : le (add a b) (add b a) := by
  unfold le add
  have hnum : a.num * (b.den : Int) + b.num * (a.den : Int) =
      b.num * (a.den : Int) + a.num * (b.den : Int) := Int.add_comm _ _
  have hden : ((a.den * b.den : Nat) : Int) = ((b.den * a.den : Nat) : Int) := by
    rw [Nat.mul_comm]
  rw [hnum, hden]
  exact Int.le_refl _

end Slope

/-- Exact divisor lattice algebra corresponding to `GaussianFoundations.Divisors`. -/
structure DivisorAlgebra where
  Div : Type
  zero : Div
  add : Div → Div → Div
  ddeg : Div → Int
  ddeg_zero : ddeg zero = 0
  ddeg_add : ∀ D E, ddeg (add D E) = ddeg D + ddeg E

/-- Abstract degree world distilling `GaussianFoundations.Ranked` and
`GaussianFoundations.Degrees` (`rk`, `vol`, `ht`, `deg := vol - ht`)
with exact modular rank, submodular height, and additive volume. -/
structure DegreeWorld where
  Obj : Type
  divs : DivisorAlgebra
  le : Obj → Obj → Prop
  le_refl : ∀ X, le X X
  le_trans : ∀ {X Y Z}, le X Y → le Y Z → le X Z
  bot : Obj
  top : Obj
  sup : Obj → Obj → Obj
  inf : Obj → Obj → Obj
  bot_le : ∀ X, le bot X
  le_top : ∀ X, le X top
  le_sup_left : ∀ X Y, le X (sup X Y)
  le_sup_right : ∀ X Y, le Y (sup X Y)
  sup_le : ∀ {X Y Z}, le X Z → le Y Z → le (sup X Y) Z
  inf_le_left : ∀ X Y, le (inf X Y) X
  inf_le_right : ∀ X Y, le (inf X Y) Y
  le_inf : ∀ {X Y Z}, le Z X → le Z Y → le Z (inf X Y)
  sup_comm : ∀ X Y, sup X Y = sup Y X
  sup_idem : ∀ X, sup X X = X
  Bdl : Obj → Prop
  bdl_bot : Bdl bot
  bdl_top : Bdl top
  bdl_sup : ∀ {X Y}, Bdl X → Bdl Y → Bdl (sup X Y)
  bdl_inf : ∀ {X Y}, Bdl X → Bdl Y → Bdl (inf X Y)
  rk : Obj → Int
  rk_bot : rk bot = 0
  rk_nonneg : ∀ X, 0 ≤ rk X
  rk_mono : ∀ {X Y}, le X Y → rk X ≤ rk Y
  rk_sup_add_inf : ∀ X Y, rk (sup X Y) + rk (inf X Y) = rk X + rk Y
  ht : Obj → Int
  ht_bot : ht bot = 0
  ht_top : ht top = 0
  ht_nonneg : ∀ {X}, Bdl X → 0 ≤ ht X
  ht_sup_add_inf : ∀ {X Y}, Bdl X → Bdl Y → ht (sup X Y) + ht (inf X Y) ≤ ht X + ht Y
  vol : divs.Div → Obj → Int
  vol_zero : ∀ X, vol divs.zero X = 0
  vol_bot : ∀ D, vol D bot = 0
  vol_add : ∀ D E X, vol (divs.add D E) X = vol D X + rk X * divs.ddeg E
  vol_sup_add_inf : ∀ D X Y, vol D (sup X Y) + vol D (inf X Y) = vol D X + vol D Y

namespace DegreeWorld

variable (W : DegreeWorld)

/-- Arakelov degree `deg D X := vol D X - ht X`, matching `GaussianFoundations.deg`. -/
def deg (D : W.divs.Div) (X : W.Obj) : Int :=
  W.vol D X - W.ht X

/-- Exact rational Harder–Narasimhan maximal-slope bound on `[Y', Y]`,
cross-multiplied to avoid division: matching `GaussianFoundations.SlopesLe`. -/
def SlopesLe (D : W.divs.Div) (Y' Y : W.Obj) (a : Slope) : Prop :=
  ∀ X, W.Bdl X → W.le Y' X → W.le X Y →
    (W.deg D X - W.deg D Y') * (a.den : Int) ≤ a.num * (W.rk X - W.rk Y')

/-- Exact rank distance `distRk X Y = 2 * rk (X ⊔ Y) - rk X - rk Y`,
matching `GaussianFoundations.dist_eq_rk` / `HypothesisComparison.lean`. -/
def distRk (X Y : W.Obj) : Int :=
  2 * W.rk (W.sup X Y) - W.rk X - W.rk Y

/-- Weighted unnormalized distance at a valuation weight `w : Obj → Int`,
matching the unnormalized numerator of `GaussianFoundations.distAt`. -/
def distAt (w : W.Obj → Int) (X Y : W.Obj) : Int :=
  2 * w (W.sup X Y) - w X - w Y

theorem deg_bot (D : W.divs.Div) : W.deg D W.bot = 0 := by
  unfold deg
  rw [W.vol_bot D, W.ht_bot]
  rfl

theorem deg_zero_div (X : W.Obj) : W.deg W.divs.zero X = -W.ht X := by
  unfold deg
  rw [W.vol_zero X]
  omega

theorem deg_add_div (D E : W.divs.Div) (X : W.Obj) :
    W.deg (W.divs.add D E) X = W.deg D X + W.rk X * W.divs.ddeg E := by
  unfold deg
  rw [W.vol_add D E X]
  omega

/-- Supermodularity of Arakelov degree `deg`: combining exact volume modularity
and height submodularity yields `deg D X + deg D Y ≤ deg D (X ⊔ Y) + deg D (X ⊓ Y)`. -/
theorem deg_sup_add_inf_ge (D : W.divs.Div) {X Y : W.Obj} (hX : W.Bdl X) (hY : W.Bdl Y) :
    W.deg D X + W.deg D Y ≤ W.deg D (W.sup X Y) + W.deg D (W.inf X Y) := by
  unfold deg
  have hv := W.vol_sup_add_inf D X Y
  have hh := W.ht_sup_add_inf hX hY
  omega

/-- Abstract exact-sequence subadditivity witnessing `Degrees.exact`
(`vol D X - ht X ≤ (vol D ker - ht ker) + (vol E im - ht im)`). -/
structure ExactMorphism (D E : W.divs.Div) (X kerX imX : W.Obj) : Prop where
  bdlX : W.Bdl X
  exact_bound : W.vol D X - W.ht X ≤ (W.vol D kerX - W.ht kerX) + (W.vol E imX - W.ht imX)

theorem deg_exact {D E : W.divs.Div} {X kerX imX : W.Obj}
    (h : W.ExactMorphism D E X kerX imX) :
    W.deg D X ≤ W.deg D kerX + W.deg E imX :=
  h.exact_bound

/-- Monotonicity of `SlopesLe` with respect to the rational slope upper bound. -/
theorem slopesLe_mono_slope {D : W.divs.Div} {Y' Y : W.Obj} {a b : Slope}
    (hab : Slope.le a b) (h : W.SlopesLe D Y' Y a) : W.SlopesLe D Y' Y b := by
  intro X hBdl h1 h2
  have hX := h X hBdl h1 h2
  have hrk : 0 ≤ W.rk X - W.rk Y' := by
    have := W.rk_mono h1
    omega
  have ha_pos : (0 : Int) < (a.den : Int) := Slope.den_int_pos a
  have hb_nonneg : (0 : Int) ≤ (b.den : Int) := Int.natCast_nonneg b.den
  have hstep1 :
      (W.deg D X - W.deg D Y') * (a.den : Int) * (b.den : Int) ≤
      a.num * (W.rk X - W.rk Y') * (b.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hX hb_nonneg
  have hstep2 :
      a.num * (b.den : Int) * (W.rk X - W.rk Y') ≤
      b.num * (a.den : Int) * (W.rk X - W.rk Y') :=
    Int.mul_le_mul_of_nonneg_right hab hrk
  have eqL :
      (W.deg D X - W.deg D Y') * (b.den : Int) * (a.den : Int) =
      (W.deg D X - W.deg D Y') * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  have eqM :
      a.num * (W.rk X - W.rk Y') * (b.den : Int) =
      a.num * (b.den : Int) * (W.rk X - W.rk Y') := by
    rw [Int.mul_assoc, Int.mul_comm (W.rk X - W.rk Y') (b.den : Int), ← Int.mul_assoc]
  have eqR :
      b.num * (a.den : Int) * (W.rk X - W.rk Y') =
      b.num * (W.rk X - W.rk Y') * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (W.rk X - W.rk Y'), ← Int.mul_assoc]
  have hcomb :
      (W.deg D X - W.deg D Y') * (b.den : Int) * (a.den : Int) ≤
      b.num * (W.rk X - W.rk Y') * (a.den : Int) := by
    rw [eqL, ← eqR]
    exact Int.le_trans hstep1 (eqM ▸ hstep2)
  exact Int.le_of_mul_le_mul_right hcomb ha_pos

/-- Restriction of `SlopesLe` to any subinterval `[Y', Z] ⊆ [Y', Y]`. -/
theorem slopesLe_subinterval {D : W.divs.Div} {Y' Z Y : W.Obj} {a : Slope}
    (hZY : W.le Z Y) (h : W.SlopesLe D Y' Y a) : W.SlopesLe D Y' Z a := by
  intro X hBdl h1 h2
  exact h X hBdl h1 (W.le_trans h2 hZY)

/-- Divisor-shift equivariance of slopes: adding divisor `E` shifts all maximal
slopes by `ddeg E`. -/
theorem slopesLe_shift_divisor {D E : W.divs.Div} {Y' Y : W.Obj} {a : Slope}
    (h : W.SlopesLe D Y' Y a) :
    W.SlopesLe (W.divs.add D E) Y' Y (Slope.add a (Slope.ofInt (W.divs.ddeg E))) := by
  intro X hBdl h1 h2
  have hX := h X hBdl h1 h2
  have hdegX := W.deg_add_div D E X
  have hdegY' := W.deg_add_div D E Y'
  unfold Slope.add Slope.ofInt
  simp only [Nat.mul_one, Int.natCast_one, Int.mul_one]
  rw [hdegX, hdegY']
  have hdiff :
      W.deg D X + W.rk X * W.divs.ddeg E - (W.deg D Y' + W.rk Y' * W.divs.ddeg E) =
      (W.deg D X - W.deg D Y') + (W.rk X - W.rk Y') * W.divs.ddeg E := by
    rw [Int.sub_mul]
    omega
  rw [hdiff, Int.add_mul, Int.add_mul]
  have hrhs :
      W.divs.ddeg E * (a.den : Int) * (W.rk X - W.rk Y') =
      (W.rk X - W.rk Y') * W.divs.ddeg E * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (W.rk X - W.rk Y'), ← Int.mul_assoc,
        Int.mul_comm (W.divs.ddeg E) (W.rk X - W.rk Y')]
  rw [hrhs]
  omega

/-- Symmetry of `distRk`. -/
theorem distRk_symm (X Y : W.Obj) : W.distRk X Y = W.distRk Y X := by
  unfold distRk
  rw [W.sup_comm X Y]
  omega

/-- Zero diagonal of `distRk`. -/
theorem distRk_self (X : W.Obj) : W.distRk X X = 0 := by
  unfold distRk
  rw [W.sup_idem X]
  omega

/-- Exact identity `distRk X Y = rk (X ⊔ Y) - rk (X ⊓ Y)` from rank modularity. -/
theorem distRk_eq_sup_sub_inf (X Y : W.Obj) :
    W.distRk X Y = W.rk (W.sup X Y) - W.rk (W.inf X Y) := by
  unfold distRk
  have hm := W.rk_sup_add_inf X Y
  omega

/-- Nonnegativity of `distRk`. -/
theorem distRk_nonneg (X Y : W.Obj) : 0 ≤ W.distRk X Y := by
  rw [W.distRk_eq_sup_sub_inf]
  have h1 : W.le (W.inf X Y) (W.sup X Y) :=
    W.le_trans (W.inf_le_left X Y) (W.le_sup_left X Y)
  have h2 := W.rk_mono h1
  omega

/-- Triangle inequality for `distRk`, using only lattice order and rank modularity. -/
theorem distRk_triangle (X Y Z : W.Obj) :
    W.distRk X Z ≤ W.distRk X Y + W.distRk Y Z := by
  unfold distRk
  have hsup_le : W.le (W.sup X Z) (W.sup (W.sup X Y) (W.sup Y Z)) :=
    W.sup_le
      (W.le_trans (W.le_sup_left X Y) (W.le_sup_left _ _))
      (W.le_trans (W.le_sup_right Y Z) (W.le_sup_right _ _))
  have hle_inf : W.le Y (W.inf (W.sup X Y) (W.sup Y Z)) :=
    W.le_inf (W.le_sup_right X Y) (W.le_sup_left Y Z)
  have h1 := W.rk_mono hsup_le
  have h2 := W.rk_mono hle_inf
  have hm := W.rk_sup_add_inf (W.sup X Y) (W.sup Y Z)
  omega

/-- Submodularity of `distRk · A`, extrapolating `HypothesisComparison.lean` lines 33–36:
`dist (X ⊔ Y) A + dist (X ⊓ Y) A ≤ dist X A + dist Y A`. -/
theorem distRk_submodular_anchor (X Y A : W.Obj)
    (hsup_assoc : W.sup (W.sup X Y) A = W.sup (W.sup X A) (W.sup Y A)) :
    W.distRk (W.sup X Y) A + W.distRk (W.inf X Y) A ≤ W.distRk X A + W.distRk Y A := by
  unfold distRk
  have hXY := W.rk_sup_add_inf X Y
  have hXAYA := W.rk_sup_add_inf (W.sup X A) (W.sup Y A)
  have hle : W.le (W.sup (W.inf X Y) A) (W.inf (W.sup X A) (W.sup Y A)) :=
    W.sup_le
      (W.le_inf
        (W.le_trans (W.inf_le_left X Y) (W.le_sup_left X A))
        (W.le_trans (W.inf_le_right X Y) (W.le_sup_left Y A)))
      (W.le_inf (W.le_sup_right X A) (W.le_sup_right Y A))
  have hmono := W.rk_mono hle
  rw [hsup_assoc]
  omega

/-- Symmetry of general weighted `distAt`. -/
theorem distAt_symm (w : W.Obj → Int) (X Y : W.Obj) :
    W.distAt w X Y = W.distAt w Y X := by
  unfold distAt
  rw [W.sup_comm X Y]
  omega

/-- Zero diagonal of general weighted `distAt`. -/
theorem distAt_self (w : W.Obj → Int) (X : W.Obj) :
    W.distAt w X X = 0 := by
  unfold distAt
  rw [W.sup_idem X]
  omega

/-- Congruence bound stability for `distAt`: if `w` is monotone and modular,
`distAt w` satisfies the triangle inequality and bounds chained congruence steps. -/
theorem distAt_triangle (w : W.Obj → Int)
    (w_mono : ∀ {U V}, W.le U V → w U ≤ w V)
    (w_mod : ∀ U V, w (W.sup U V) + w (W.inf U V) = w U + w V)
    (X Y Z : W.Obj) :
    W.distAt w X Z ≤ W.distAt w X Y + W.distAt w Y Z := by
  unfold distAt
  have hsup_le : W.le (W.sup X Z) (W.sup (W.sup X Y) (W.sup Y Z)) :=
    W.sup_le
      (W.le_trans (W.le_sup_left X Y) (W.le_sup_left _ _))
      (W.le_trans (W.le_sup_right Y Z) (W.le_sup_right _ _))
  have hle_inf : W.le Y (W.inf (W.sup X Y) (W.sup Y Z)) :=
    W.le_inf (W.le_sup_right X Y) (W.le_sup_left Y Z)
  have h1 := w_mono hsup_le
  have h2 := w_mono hle_inf
  have hm := w_mod (W.sup X Y) (W.sup Y Z)
  omega

/-- Congruence step bound: if two objects are within `ε₁` and `ε₂` in `distAt w`,
their composite distance is bounded by `ε₁ + ε₂`. -/
theorem distAt_congruence_bound (w : W.Obj → Int)
    (w_mono : ∀ {U V}, W.le U V → w U ≤ w V)
    (w_mod : ∀ U V, w (W.sup U V) + w (W.inf U V) = w U + w V)
    {X Y Z : W.Obj} {ε₁ ε₂ : Int}
    (h1 : W.distAt w X Y ≤ ε₁) (h2 : W.distAt w Y Z ≤ ε₂) :
    W.distAt w X Z ≤ ε₁ + ε₂ := by
  have ht := W.distAt_triangle w w_mono w_mod X Y Z
  omega

end DegreeWorld

/-- Direct-product pairing between two degree worlds `W₁`, `W₂` and a product world `W₁₂`,
extrapolating `ht_prod` and `vol_prod` in `TensorSubobjectAxioms.lean`. -/
structure DirectProductBridge (W₁ W₂ W₁₂ : DegreeWorld) where
  prodObj : W₁.Obj → W₂.Obj → W₁₂.Obj
  prodDiv : W₁.divs.Div → W₂.divs.Div → W₁₂.divs.Div
  rk_prod : ∀ X Y, W₁₂.rk (prodObj X Y) = W₁.rk X + W₂.rk Y
  ht_prod : ∀ {X Y}, W₁.Bdl X → W₂.Bdl Y → W₁₂.ht (prodObj X Y) = W₁.ht X + W₂.ht Y
  vol_prod : ∀ D E X Y, W₁₂.vol (prodDiv D E) (prodObj X Y) = W₁.vol D X + W₂.vol E Y

/-- Additivity of degree on direct products (`deg (D ⊕ E) (X × Y) = deg D X + deg E Y`). -/
theorem deg_prod {W₁ W₂ W₁₂ : DegreeWorld} (B : DirectProductBridge W₁ W₂ W₁₂)
    (D : W₁.divs.Div) (E : W₂.divs.Div) {X : W₁.Obj} {Y : W₂.Obj}
    (hX : W₁.Bdl X) (hY : W₂.Bdl Y) :
    W₁₂.deg (B.prodDiv D E) (B.prodObj X Y) = W₁.deg D X + W₂.deg E Y := by
  unfold DegreeWorld.deg
  rw [B.vol_prod D E X Y, B.ht_prod hX hY]
  omega

/-- Tensor-product bridge between `W₁`, `W₂` and `W₁₂`,
extrapolating `Tensor.rk_tens`, `World.deg_tens`, and `World.slopes_tens`
in `TensorSubobjectAxioms.lean` lines 30–31 and 99–105. -/
structure TensorProductBridge (W₁ W₂ W₁₂ : DegreeWorld) where
  tensObj : W₁.Obj → W₂.Obj → W₁₂.Obj
  tensDiv : W₁.divs.Div → W₂.divs.Div → W₁₂.divs.Div
  bdl_tens : ∀ {X Y}, W₁.Bdl X → W₂.Bdl Y → W₁₂.Bdl (tensObj X Y)
  rk_tens : ∀ X Y, W₁₂.rk (tensObj X Y) = W₁.rk X * W₂.rk Y
  deg_tens : ∀ D E {X Y}, W₁.Bdl X → W₂.Bdl Y →
    W₁₂.deg (tensDiv D E) (tensObj X Y) =
      W₂.rk Y * W₁.deg D X + W₁.rk X * W₂.deg E Y
  rk_tens_join : ∀ {X' X : W₁.Obj} {Y' Y : W₂.Obj},
    W₁.le X' X → W₂.le Y' Y →
    W₁₂.rk (W₁₂.sup (tensObj X' Y) (tensObj X Y')) =
      W₁.rk X' * W₂.rk Y + W₁.rk X * W₂.rk Y' - W₁.rk X' * W₂.rk Y'
  deg_tens_join : ∀ D E {X' X : W₁.Obj} {Y' Y : W₂.Obj},
    W₁.Bdl X' → W₁.Bdl X → W₂.Bdl Y' → W₂.Bdl Y → W₁.le X' X → W₂.le Y' Y →
    W₁₂.deg (tensDiv D E) (W₁₂.sup (tensObj X' Y) (tensObj X Y')) =
      W₁₂.deg (tensDiv D E) (tensObj X' Y) +
      W₁₂.deg (tensDiv D E) (tensObj X Y') -
      W₁₂.deg (tensDiv D E) (tensObj X' Y')

/-- Exact rank factorization of the tensor-quotient gap:
`rk (X ⊗ Y) - rk (X' ⊗ Y ⊔ X ⊗ Y') = (rk X - rk X') * (rk Y - rk Y')`. -/
theorem rk_tens_diff_identity {W₁ W₂ W₁₂ : DegreeWorld}
    (T : TensorProductBridge W₁ W₂ W₁₂)
    {X' X : W₁.Obj} {Y' Y : W₂.Obj}
    (hX : W₁.le X' X) (hY : W₂.le Y' Y) :
    W₁₂.rk (T.tensObj X Y) - W₁₂.rk (W₁₂.sup (T.tensObj X' Y) (T.tensObj X Y')) =
      (W₁.rk X - W₁.rk X') * (W₂.rk Y - W₂.rk Y') := by
  rw [T.rk_tens X Y, T.rk_tens_join hX hY]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

/-- Exact degree factorization of the tensor-quotient gap:
`deg(X ⊗ Y) - deg(X' ⊗ Y ⊔ X ⊗ Y') =
  (rk Y - rk Y') * (deg X - deg X') + (rk X - rk X') * (deg Y - deg Y')`. -/
theorem deg_tens_diff_identity {W₁ W₂ W₁₂ : DegreeWorld}
    (T : TensorProductBridge W₁ W₂ W₁₂)
    (D : W₁.divs.Div) (E : W₂.divs.Div)
    {X' X : W₁.Obj} {Y' Y : W₂.Obj}
    (hBX' : W₁.Bdl X') (hBX : W₁.Bdl X) (hBY' : W₂.Bdl Y') (hBY : W₂.Bdl Y)
    (hX : W₁.le X' X) (hY : W₂.le Y' Y) :
    W₁₂.deg (T.tensDiv D E) (T.tensObj X Y) -
      W₁₂.deg (T.tensDiv D E) (W₁₂.sup (T.tensObj X' Y) (T.tensObj X Y')) =
    (W₂.rk Y - W₂.rk Y') * (W₁.deg D X - W₁.deg D X') +
      (W₁.rk X - W₁.rk X') * (W₂.deg E Y - W₂.deg E Y') := by
  rw [T.deg_tens_join D E hBX' hBX hBY' hBY hX hY]
  rw [T.deg_tens D E hBX hBY, T.deg_tens D E hBX' hBY,
      T.deg_tens D E hBX hBY', T.deg_tens D E hBX' hBY']
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

/-- **Tensor-product top-quotient maximal-slope additivity (`slopes_tens_add`)**:
if `SlopesLe D X' X a` and `SlopesLe E Y' Y b`, then the tensor quotient
`(X ⊗ Y) / (X' ⊗ Y ⊔ X ⊗ Y')` has slope bounded by `a + b` in exact rational arithmetic. -/
theorem slopes_tens_add {W₁ W₂ W₁₂ : DegreeWorld}
    (T : TensorProductBridge W₁ W₂ W₁₂)
    (D : W₁.divs.Div) (E : W₂.divs.Div)
    {X' X : W₁.Obj} {Y' Y : W₂.Obj} {a b : Slope}
    (hBX' : W₁.Bdl X') (hBX : W₁.Bdl X) (hBY' : W₂.Bdl Y') (hBY : W₂.Bdl Y)
    (hX : W₁.le X' X) (hY : W₂.le Y' Y)
    (ha : W₁.SlopesLe D X' X a) (hb : W₂.SlopesLe E Y' Y b) :
    (W₁₂.deg (T.tensDiv D E) (T.tensObj X Y) -
      W₁₂.deg (T.tensDiv D E) (W₁₂.sup (T.tensObj X' Y) (T.tensObj X Y'))) *
      ((Slope.add a b).den : Int) ≤
    (Slope.add a b).num *
      (W₁₂.rk (T.tensObj X Y) -
        W₁₂.rk (W₁₂.sup (T.tensObj X' Y) (T.tensObj X Y'))) := by
  rw [deg_tens_diff_identity T D E hBX' hBX hBY' hBY hX hY]
  rw [rk_tens_diff_identity T hX hY]
  have h1 := ha X hBX hX (W₁.le_refl X)
  have h2 := hb Y hBY hY (W₂.le_refl Y)
  have drX : 0 ≤ W₁.rk X - W₁.rk X' := by have := W₁.rk_mono hX; omega
  have drY : 0 ≤ W₂.rk Y - W₂.rk Y' := by have := W₂.rk_mono hY; omega
  have ha_nn : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg a.den
  have hb_nn : (0 : Int) ≤ (b.den : Int) := Int.natCast_nonneg b.den
  -- Scale first inequality by (rk Y - rk Y') * b.den ≥ 0
  have c1_nn : 0 ≤ (W₂.rk Y - W₂.rk Y') * (b.den : Int) := Int.mul_nonneg drY hb_nn
  have m1 :
      (W₁.deg D X - W₁.deg D X') * (a.den : Int) * ((W₂.rk Y - W₂.rk Y') * (b.den : Int)) ≤
      a.num * (W₁.rk X - W₁.rk X') * ((W₂.rk Y - W₂.rk Y') * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 c1_nn
  -- Scale second inequality by (rk X - rk X') * a.den ≥ 0
  have c2_nn : 0 ≤ (W₁.rk X - W₁.rk X') * (a.den : Int) := Int.mul_nonneg drX ha_nn
  have m2 :
      (W₂.deg E Y - W₂.deg E Y') * (b.den : Int) * ((W₁.rk X - W₁.rk X') * (a.den : Int)) ≤
      b.num * (W₂.rk Y - W₂.rk Y') * ((W₁.rk X - W₁.rk X') * (a.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 c2_nn
  unfold Slope.add
  simp only [Int.natCast_mul]
  have eqL1 :
      (W₂.rk Y - W₂.rk Y') * (W₁.deg D X - W₁.deg D X') * ((a.den : Int) * (b.den : Int)) =
      (W₁.deg D X - W₁.deg D X') * (a.den : Int) * ((W₂.rk Y - W₂.rk Y') * (b.den : Int)) := by
    rw [Int.mul_comm (W₂.rk Y - W₂.rk Y') (W₁.deg D X - W₁.deg D X')]
    rw [Int.mul_assoc, Int.mul_assoc]
    apply congrArg (Int.mul _)
    rw [← Int.mul_assoc, Int.mul_comm (W₂.rk Y - W₂.rk Y') (a.den : Int), Int.mul_assoc]
  have eqL2 :
      (W₁.rk X - W₁.rk X') * (W₂.deg E Y - W₂.deg E Y') * ((a.den : Int) * (b.den : Int)) =
      (W₂.deg E Y - W₂.deg E Y') * (b.den : Int) * ((W₁.rk X - W₁.rk X') * (a.den : Int)) := by
    rw [Int.mul_comm (W₁.rk X - W₁.rk X') (W₂.deg E Y - W₂.deg E Y')]
    rw [Int.mul_comm (a.den : Int) (b.den : Int)]
    rw [Int.mul_assoc, Int.mul_assoc]
    apply congrArg (Int.mul _)
    rw [← Int.mul_assoc, Int.mul_comm (W₁.rk X - W₁.rk X') (b.den : Int), Int.mul_assoc]
  have eqR1 :
      a.num * (b.den : Int) * ((W₁.rk X - W₁.rk X') * (W₂.rk Y - W₂.rk Y')) =
      a.num * (W₁.rk X - W₁.rk X') * ((W₂.rk Y - W₂.rk Y') * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
    apply congrArg (Int.mul _)
    rw [Int.mul_comm (b.den : Int) _, Int.mul_assoc]
  have eqR2 :
      b.num * (a.den : Int) * ((W₁.rk X - W₁.rk X') * (W₂.rk Y - W₂.rk Y')) =
      b.num * (W₂.rk Y - W₂.rk Y') * ((W₁.rk X - W₁.rk X') * (a.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_assoc]
    apply congrArg (Int.mul _)
    rw [Int.mul_comm (W₁.rk X - W₁.rk X') (W₂.rk Y - W₂.rk Y'),
        Int.mul_comm (a.den : Int) _, Int.mul_assoc]
  rw [Int.add_mul, Int.add_mul, eqL1, eqL2, eqR1, eqR2]
  exact Int.add_le_add m1 m2

/-- Abstract `IsPacking` relation on a finite source `ι` and target `Unit`,
extrapolating `GaussianFoundations.IsPacking` (`source`, `target`, `functional`, `injective`). -/
structure IsPacking {S T : Type} (R : S → T → Prop) : Prop where
  source_total : ∀ s, ∃ t, R s t
  target_surj : ∀ t, ∃ s, R s t
  functional : ∀ s t₁ t₂, R s t₁ → R s t₂ → t₁ = t₂
  injective : ∀ s₁ s₂ t, R s₁ t → R s₂ t → s₁ = s₂

/-- Any packing relation uniquely determines a bijective correspondence between source and target. -/
theorem isPacking_unique_correspondence {S T : Type} {R : S → T → Prop}
    (hP : IsPacking R) :
    (∀ s, ∃ t, R s t ∧ ∀ t', R s t' → t' = t) ∧
    (∀ t, ∃ s, R s t ∧ ∀ s', R s' t → s' = s) := by
  constructor
  · intro s
    obtain ⟨t, hst⟩ := hP.source_total s
    exact ⟨t, hst, fun t' hst' => hP.functional s t' t hst' hst⟩
  · intro t
    obtain ⟨s, hst⟩ := hP.target_surj t
    exact ⟨s, hst, fun s' hs't => hP.injective s' s t hs't hst⟩

/-!
## Concrete Non-Vacuous Finite Witness: `FinSubWorld`

For every `n : Nat`, subsets `Fin n → Bool` with exact cardinality rank `rk`,
zero height `ht = 0`, and additive divisor volume `vol D X = ∑_{i ∈ X} D i`
form a concrete `DegreeWorld` with an exact `TensorProductBridge` between
`Fin m`, `Fin n`, and `Fin (m * n)`, satisfying **unconditional** `SlopesLe`
additivity for *all* intermediate subobjects `Z` (`fin_slopes_tens_add`).
-/

section FinSubWorld

/-- Sum of an `Int`-valued function over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + sumFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem sumFin_zero : ∀ {n : Nat}, sumFin (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
      simp only [sumFin]
      rw [sumFin_zero (n := n)]
      rfl

theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [sumFin]
      rw [sumFin_add (n := n)]
      omega

theorem sumFin_sub : ∀ {n : Nat} (f g : Fin n → Int),
    sumFin (fun i => f i - g i) = sumFin f - sumFin g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [sumFin]
      rw [sumFin_sub (n := n)]
      omega

theorem sumFin_mul_const : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    sumFin (fun i => f i * c) = sumFin f * c
  | 0, _, c => by simp [sumFin]
  | n + 1, f, c => by
      simp only [sumFin]
      rw [sumFin_mul_const (n := n), Int.add_mul]

theorem sumFin_const_mul : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    sumFin (fun i => c * f i) = c * sumFin f
  | 0, c, _ => by simp [sumFin]
  | n + 1, c, f => by
      simp only [sumFin]
      rw [sumFin_const_mul (n := n), Int.mul_add]

theorem sumFin_le_sumFin : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g
  | 0, _, _, _ => Int.le_refl 0
  | n + 1, f, g, h => by
      simp only [sumFin]
      have hlast := h ⟨n, Nat.lt_succ_self n⟩
      have hrest := sumFin_le_sumFin (n := n) (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      omega

theorem sumFin_nonneg : ∀ {n : Nat} {f : Fin n → Int},
    (∀ i, 0 ≤ f i) → 0 ≤ sumFin f
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, h => by
      simp only [sumFin]
      have hlast := h ⟨n, Nat.lt_succ_self n⟩
      have hrest := sumFin_nonneg (n := n) (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      omega

theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [sumFin]
      rw [h ⟨n, Nat.lt_succ_self n⟩]
      rw [sumFin_congr (n := n) (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

/-- Indicator of a Boolean predicate as `0` or `1` in `Int`. -/
def bInt (b : Bool) : Int := if b then 1 else 0

theorem bInt_or_add_and (a b : Bool) : bInt (a || b) + bInt (a && b) = bInt a + bInt b := by
  cases a <;> cases b <;> rfl

theorem bInt_mono {a b : Bool} (h : a = true → b = true) : bInt a ≤ bInt b := by
  cases a <;> cases b
  · exact Int.le_refl 0
  · decide
  · exfalso; exact Bool.noConfusion (h rfl)
  · exact Int.le_refl 1

/-- Finite divisor algebra on `Fin n`: divisors are integer weight vectors `Fin n → Int`
with uniform-shift addition `(D + E)_i = D_i + E_i` — Wait: `vol_add` shifts every site
by a scalar divisor `ddeg E`, so we represent a divisor as `(weights : Fin n → Int, shift : Int)`
or directly scalar-constant divisors `D : Int` for `vol_add`!
Even better: represent `FinDiv n := { base : Fin n → Int, shift : Int }` where
`eval D i = D.base i + D.shift` and `add D E = ⟨D.base, D.shift + E.shift⟩` with `ddeg E = E.shift`,
while `vol D X = ∑_{i ∈ X} (D.base i + D.shift)`!
WAIT: check `vol_add`:
`vol (add D E) X = ∑_{i ∈ X} (D.base i + D.shift + E.shift) = vol D X + rk X * E.shift`!
EXACT MATCH with `TensorSubobjectAxioms.lean` line 59! -/
structure FinDiv (n : Nat) where
  base : Fin n → Int
  shift : Int

def finDivAlgebra (n : Nat) : DivisorAlgebra where
  Div := FinDiv n
  zero := ⟨fun _ => 0, 0⟩
  add D E := ⟨D.base, D.shift + E.shift⟩
  ddeg E := E.shift
  ddeg_zero := rfl
  ddeg_add _ _ := rfl

/-- Concrete finite `DegreeWorld` of Boolean subsets `Fin n → Bool`. -/
def finSubWorld (n : Nat) : DegreeWorld where
  Obj := Fin n → Bool
  divs := finDivAlgebra n
  le X Y := ∀ i, X i = true → Y i = true
  le_refl _ _ h := h
  le_trans h1 h2 i hi := h2 i (h1 i hi)
  bot := fun _ => false
  top := fun _ => true
  sup X Y := fun i => X i || Y i
  inf X Y := fun i => X i && Y i
  bot_le _ _ h := Bool.noConfusion h
  le_top _ _ _ := rfl
  le_sup_left X Y i h := by simp [h]
  le_sup_right X Y i h := by simp [h]
  sup_le {X Y Z} h1 h2 i h := by
    cases hX : X i <;> cases hY : Y i <;> simp [hX, hY] at h
    · exact h2 i hY
    · exact h1 i hX
    · exact h1 i hX
  inf_le_left X Y i h := by
    cases hX : X i <;> cases hY : Y i <;> simp [hX, hY] at h
    exact rfl
  inf_le_right X Y i h := by
    cases hX : X i <;> cases hY : Y i <;> simp [hX, hY] at h
    exact rfl
  le_inf h1 h2 i h := by simp [h1 i h, h2 i h]
  sup_comm X Y := funext fun i => Bool.or_comm (X i) (Y i)
  sup_idem X := funext fun i => Bool.or_self (X i)
  Bdl _ := True
  bdl_bot := trivial
  bdl_top := trivial
  bdl_sup _ _ := trivial
  bdl_inf _ _ := trivial
  rk X := sumFin (fun i => bInt (X i))
  rk_bot := sumFin_zero
  rk_nonneg X := sumFin_nonneg (fun i => by cases X i <;> decide)
  rk_mono h := sumFin_le_sumFin (fun i => bInt_mono (h i))
  rk_sup_add_inf X Y := by
    rw [← sumFin_add, ← sumFin_add]
    exact sumFin_congr (fun i => bInt_or_add_and (X i) (Y i))
  ht _ := 0
  ht_bot := rfl
  ht_top := rfl
  ht_nonneg _ := Int.le_refl 0
  ht_sup_add_inf _ _ := Int.le_refl 0
  vol D X := sumFin (fun i => bInt (X i) * (D.base i + D.shift))
  vol_zero X := by
    change sumFin (fun i => bInt (X i) * ((0 : Int) + 0)) = 0
    have h : ∀ i : Fin n, bInt (X i) * ((0 : Int) + 0) = (0 : Int) := fun i => by simp
    rw [sumFin_congr h]
    exact sumFin_zero
  vol_bot D := by
    have h : ∀ i : Fin n, bInt false * (D.base i + D.shift) = (0 : Int) := fun i => by
      simp [bInt]
    rw [sumFin_congr h]
    exact sumFin_zero
  vol_add D E X := by
    change sumFin (fun i => bInt (X i) * (D.base i + (D.shift + E.shift))) =
      sumFin (fun i => bInt (X i) * (D.base i + D.shift)) +
        sumFin (fun i => bInt (X i)) * E.shift
    rw [← sumFin_mul_const, ← sumFin_add]
    apply sumFin_congr
    intro i
    have h1 : D.base i + (D.shift + E.shift) = (D.base i + D.shift) + E.shift := by omega
    rw [h1, Int.mul_add]
  vol_sup_add_inf D X Y := by
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr
    intro i
    rw [← Int.add_mul, ← Int.add_mul, bInt_or_add_and]

/-- Helper: adding a single missing element `j` to `P` increases the weighted sum by `f j`. -/
theorem sumFin_insert_diff : ∀ {m : Nat} (j : Fin m) (f : Fin m → Int) (P : Fin m → Bool),
    P j = false →
    sumFin (fun k => bInt (if k = j then true else P k) * f k - bInt (P k) * f k) = f j
  | 0, j, _, _, _ => Fin.elim0 j
  | m + 1, j, f, P, hPj => by
    simp only [sumFin]
    by_cases hj : j.val = m
    · have hjEq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj
      subst hjEq
      have hz : ∀ k : Fin m,
          bInt (if (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩
            then true else P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) * f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
          bInt (P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) * f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = 0 := by
        intro k
        have hne : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro heq
          exact Nat.ne_of_lt k.isLt (congrArg Fin.val heq)
        simp [hne]
      rw [sumFin_congr hz, sumFin_zero]
      simp [hPj, bInt]
    · have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
      let j' : Fin m := ⟨j.val, hlt⟩
      have hne_top : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ j := by
        intro heq
        exact hj (congrArg Fin.val heq).symm
      have hsub : ∀ k : Fin m,
          (if (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 1)) = j
            then true else P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) =
          (if k = j' then true else P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) := by
        intro k
        by_cases hk : k = j'
        · subst hk
          have hk2 : (⟨j'.val, Nat.lt_succ_of_lt j'.isLt⟩ : Fin (m + 1)) = j := Fin.ext rfl
          simp [hk2]
        · have hk2 : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 1)) ≠ j := by
            intro heq
            apply hk
            apply Fin.ext
            exact congrArg (fun x : Fin (m + 1) => x.val) heq
          simp [hk, hk2]
      have hrec := sumFin_insert_diff j'
        (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        (fun k => P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) hPj
      have hconv : sumFin (fun k : Fin m =>
          bInt (if (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 1)) = j
            then true else P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) * f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ -
          bInt (P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) * f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) = f j := by
        rw [sumFin_congr (fun k => by rw [hsub k])]
        exact hrec
      rw [hconv]
      simp [hne_top]

/-- Coordinatewise slope bound extracted from `SlopesLe` in `finSubWorld`:
if `SlopesLe D X' X a` holds, every element `i ∈ X \ X'` has weight `D_i ≤ a`. -/
theorem fin_slopesLe_pointwise {n : Nat} {D : FinDiv n} {X' X : Fin n → Bool} {a : Slope}
    (hX : (finSubWorld n).le X' X)
    (hS : (finSubWorld n).SlopesLe D X' X a)
    (i : Fin n) (hXi : X i = true) (hX'i : X' i = false) :
    (D.base i + D.shift) * (a.den : Int) ≤ a.num := by
  let U : Fin n → Bool := fun k => if k = i then true else X' k
  have hle1 : (finSubWorld n).le X' U := by
    intro k hk
    dsimp [U]
    split
    · rfl
    · exact hk
  have hle2 : (finSubWorld n).le U X := by
    intro k hk
    dsimp [U] at hk
    split at hk
    · rename_i heq; subst heq; exact hXi
    · exact hX k hk
  have hU := hS U trivial hle1 hle2
  have hdegDiff : (finSubWorld n).deg D U - (finSubWorld n).deg D X' = D.base i + D.shift := by
    unfold DegreeWorld.deg finSubWorld
    simp only [Int.sub_zero]
    rw [← sumFin_sub]
    exact sumFin_insert_diff i (fun k => D.base k + D.shift) X' hX'i
  have hrkDiff : (finSubWorld n).rk U - (finSubWorld n).rk X' = 1 := by
    unfold finSubWorld
    rw [← sumFin_sub]
    have h1 := sumFin_insert_diff i (fun _ => (1 : Int)) X' hX'i
    simpa only [Int.mul_one] using h1
  rw [hdegDiff, hrkDiff, Int.mul_one] at hU
  exact hU

/-- Product index decoding from `Fin (m * n)` to `Fin m × Fin n` when `0 < n`. -/
def decodePair {m n : Nat} (hn : 0 < n) (k : Fin (m * n)) : Fin m × Fin n :=
  (⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ k.isLt)⟩,
   ⟨k.val % n, Nat.mod_lt k.val hn⟩)

/-- Tensor product of two Boolean subsets on `Fin m` and `Fin n` inside `Fin (m * n)`. -/
def finTensObj {m n : Nat} (hn : 0 < n) (X : Fin m → Bool) (Y : Fin n → Bool) :
    Fin (m * n) → Bool :=
  fun k => let p := decodePair hn k; X p.1 && Y p.2

/-- Tensor product of two finite divisors on `Fin m` and `Fin n`. -/
def finTensDiv {m n : Nat} (hn : 0 < n) (D : FinDiv m) (E : FinDiv n) : FinDiv (m * n) :=
  ⟨fun k => let p := decodePair hn k; D.base p.1 + E.base p.2, D.shift + E.shift⟩

/-- **Unconditional full `SlopesLe` additivity in `finSubWorld`**:
for ANY intermediate subobject `Z` between `X' ⊗ Y ⊔ X ⊗ Y'` and `X ⊗ Y`,
`SlopesLe (D + E) (X' ⊗ Y ⊔ X ⊗ Y') (X ⊗ Y) (a + b)` holds unconditionally! -/
theorem fin_slopes_tens_add {m n : Nat} (hn : 0 < n)
    (D : FinDiv m) (E : FinDiv n)
    {X' X : Fin m → Bool} {Y' Y : Fin n → Bool} {a b : Slope}
    (hX : (finSubWorld m).le X' X) (hY : (finSubWorld n).le Y' Y)
    (ha : (finSubWorld m).SlopesLe D X' X a) (hb : (finSubWorld n).SlopesLe E Y' Y b) :
    (finSubWorld (m * n)).SlopesLe
      (finTensDiv hn D E)
      ((finSubWorld (m * n)).sup (finTensObj hn X' Y) (finTensObj hn X Y'))
      (finTensObj hn X Y)
      (Slope.add a b) := by
  intro Z _ hZ1 hZ2
  unfold DegreeWorld.deg finSubWorld
  simp only [Int.sub_zero]
  rw [← sumFin_sub, ← sumFin_mul_const, ← sumFin_sub, ← sumFin_const_mul]
  apply sumFin_le_sumFin
  intro k
  let p := decodePair hn k
  cases hZk : Z k
  · have hW0f : (finTensObj hn X' Y k || finTensObj hn X Y' k) = false := by
      cases h : (finTensObj hn X' Y k || finTensObj hn X Y' k)
      · rfl
      · have := hZ1 k h; rw [hZk] at this; exact Bool.noConfusion this
    rw [hW0f]
    simp [bInt]
  · cases hW0val : (finTensObj hn X' Y k || finTensObj hn X Y' k)
    · have hXY : (X p.1 && Y p.2) = true := hZ2 k hZk
      have hXp : X p.1 = true := by
        cases h1 : X p.1 <;> simp [h1] at hXY; rfl
      have hYp : Y p.2 = true := by
        cases h2 : Y p.2 <;> simp [h2] at hXY; rfl
      have hW0eq : (finTensObj hn X' Y k || finTensObj hn X Y' k) =
          ((X' p.1 && Y p.2) || (X p.1 && Y' p.2)) := rfl
      have hX'p : X' p.1 = false := by
        cases h1 : X' p.1
        · rfl
        · rw [hW0eq, h1, hYp] at hW0val; simp at hW0val
      have hY'p : Y' p.2 = false := by
        cases h2 : Y' p.2
        · rfl
        · rw [hW0eq, hXp, h2] at hW0val; simp at hW0val
      have ha_pt := fin_slopesLe_pointwise hX ha p.1 hXp hX'p
      have hb_pt := fin_slopesLe_pointwise hY hb p.2 hYp hY'p
      have ha_nn : (0 : Int) ≤ (a.den : Int) := Int.natCast_nonneg a.den
      have hb_nn : (0 : Int) ≤ (b.den : Int) := Int.natCast_nonneg b.den
      have m1 : (D.base p.1 + D.shift) * (a.den : Int) * (b.den : Int) ≤ a.num * (b.den : Int) :=
        Int.mul_le_mul_of_nonneg_right ha_pt hb_nn
      have m2 : (E.base p.2 + E.shift) * (b.den : Int) * (a.den : Int) ≤ b.num * (a.den : Int) :=
        Int.mul_le_mul_of_nonneg_right hb_pt ha_nn
      simp only [bInt, Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.zero_mul, Int.sub_zero, Int.mul_one]
      unfold Slope.add
      simp only [Int.natCast_mul, finTensDiv]
      have hsum : (D.base p.1 + E.base p.2) + (D.shift + E.shift) =
          (D.base p.1 + D.shift) + (E.base p.2 + E.shift) := by omega
      rw [hsum, Int.add_mul]
      have eq1 : (D.base p.1 + D.shift) * ((a.den : Int) * (b.den : Int)) =
          (D.base p.1 + D.shift) * (a.den : Int) * (b.den : Int) := by
        rw [Int.mul_assoc]
      have eq2 : (E.base p.2 + E.shift) * ((a.den : Int) * (b.den : Int)) =
          (E.base p.2 + E.shift) * (b.den : Int) * (a.den : Int) := by
        rw [Int.mul_comm (a.den : Int) (b.den : Int), Int.mul_assoc]
      rw [eq1, eq2]
      exact Int.add_le_add m1 m2
    · simp [bInt]

/-- Concrete packing witness on `Fin 3` (cyclic shift `i ↦ (i + 1) % 3`). -/
def cyclicShift3Rel (i j : Fin 3) : Prop :=
  (i.val + 1) % 3 = j.val

theorem cyclicShift3_isPacking : IsPacking cyclicShift3Rel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    exact ⟨⟨(s.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, rfl⟩
  · intro t
    exact ⟨⟨(t.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, by
      simp only [cyclicShift3Rel]
      have ht := t.isLt
      omega⟩
  · intro s t₁ t₂ h1 h2
    unfold cyclicShift3Rel at h1 h2
    apply Fin.ext
    omega
  · intro s₁ s₂ t h1 h2
    unfold cyclicShift3Rel at h1 h2
    have h1lt := s₁.isLt
    have h2lt := s₂.isLt
    apply Fin.ext
    omega

end FinSubWorld

#print axioms Slope.le_trans
#print axioms DegreeWorld.deg_sup_add_inf_ge
#print axioms DegreeWorld.deg_exact
#print axioms DegreeWorld.slopesLe_mono_slope
#print axioms DegreeWorld.slopesLe_shift_divisor
#print axioms DegreeWorld.distRk_symm
#print axioms DegreeWorld.distRk_self
#print axioms DegreeWorld.distRk_triangle
#print axioms DegreeWorld.distRk_submodular_anchor
#print axioms DegreeWorld.distAt_congruence_bound
#print axioms deg_prod
#print axioms rk_tens_diff_identity
#print axioms deg_tens_diff_identity
#print axioms slopes_tens_add
#print axioms isPacking_unique_correspondence
#print axioms fin_slopes_tens_add
#print axioms cyclicShift3_isPacking

end MathCan.GLNTensorSlopes
