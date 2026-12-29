import Init

/-!
# GLN Asymptotic Preorder, Spectral Separation, Wire Routing & Mass Cones (`Init`-only)

Extrapolates the tensor asymptotic-spectrum infrastructure of `constantterm/gln`:
- `ForMathlib/AsymptoticSpectrum/Tensor/Classes.lean`
  (`WeightedSamples`, `Classes`, `IsOrderedAddMonoid`, `boolEdgeWire`,
   `wire_le_wire_add_wire`, `exists_push_le_push_add_sum_boolEdgeWire`),
- `ForMathlib/AsymptoticSpectrum/Tensor/Image.lean` (`IsSimulatedBy`),
- `ForMathlib/AsymptoticSpectrum/Tensor/Scalars.lean` (`ValuedDomainWithHeight`),
- `ForMathlib/AsymptoticSpectrum/Tensor/Mass.lean`
  (`LogMassLE`, `LogMassLE.kron`, `Classes.logMassBounds`, `LogMassLE.height_dotProduct_le`).

All Strassen asymptotic preorder laws, monotone additive spectral functionals
(`SpectralPoint`), soundness & separation theorems (`not_asympLe_of_spectral_witness`),
wire-routing multi-hop path induction (`wire_le_path`), and multiplicative
height-bound cones (`MassCone`, `mass_mul`, `mass_pow`, `dot_bound`) are
proved in pure `Init`-only Lean 4.35.0, accompanied by concrete finite witnesses.
-/

namespace MathCan.GLNAsymptoticPreorder

/-!
## Part 1: Preordered Commutative Monoids & Asymptotic Preorder (`AsympLe`)
-/

/-- Abstract preordered commutative monoid, distilling `IsOrderedAddMonoid (Classes K V)`. -/
structure PreorderedAddCommMonoid where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  le : Carrier → Carrier → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  add_le_add : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)

namespace PreorderedAddCommMonoid

variable (M : PreorderedAddCommMonoid)

/-- Natural scalar multiplication `n • x` in `M`. -/
def nsmul : Nat → M.Carrier → M.Carrier
  | 0, _ => M.zero
  | n + 1, x => M.add (nsmul n x) x

theorem nsmul_zero (x : M.Carrier) : M.nsmul 0 x = M.zero := rfl

theorem nsmul_succ (n : Nat) (x : M.Carrier) :
    M.nsmul (n + 1) x = M.add (M.nsmul n x) x := rfl

theorem nsmul_add (m : Nat) : ∀ (n : Nat) (x : M.Carrier),
    M.nsmul (m + n) x = M.add (M.nsmul m x) (M.nsmul n x)
  | 0, x => by rw [Nat.add_zero, nsmul_zero, M.add_zero]
  | n + 1, x => by
      rw [← Nat.add_assoc, nsmul_succ, nsmul_succ, nsmul_add m n x, M.add_assoc]

theorem nsmul_add_distrib : ∀ (n : Nat) (x y : M.Carrier),
    M.nsmul n (M.add x y) = M.add (M.nsmul n x) (M.nsmul n y)
  | 0, _, _ => (M.zero_add M.zero).symm
  | n + 1, x, y => by
      simp only [nsmul]
      rw [nsmul_add_distrib n x y]
      -- (a + b) + (x + y) = (a + x) + (b + y)
      rw [M.add_assoc, M.add_assoc]
      congr 1
      rw [← M.add_assoc (M.nsmul n y) x y, M.add_comm (M.nsmul n y) x, M.add_assoc]

theorem nsmul_mul (m : Nat) : ∀ (n : Nat) (x : M.Carrier),
    M.nsmul (m * n) x = M.nsmul n (M.nsmul m x)
  | 0, x => by rw [Nat.mul_zero, nsmul_zero, nsmul_zero]
  | n + 1, x => by
      rw [Nat.mul_succ, nsmul_add, nsmul_succ, nsmul_mul m n x]

theorem nsmul_mono : ∀ (n : Nat) {x y : M.Carrier}, M.le x y → M.le (M.nsmul n x) (M.nsmul n y)
  | 0, _, _, _ => M.le_refl M.zero
  | n + 1, _, _, h => M.add_le_add (nsmul_mono n h) h

end PreorderedAddCommMonoid

/-- Exact `Nat`-valued sublinear growth (`k(n) = o(n)`):
for every `m > 0`, eventually `m * k(n) ≤ n`. -/
def Sublinear (k : Nat → Nat) : Prop :=
  ∀ m : Nat, 0 < m → ∃ N : Nat, ∀ n : Nat, N ≤ n → m * k n ≤ n

theorem sublinear_zero : Sublinear (fun _ => 0) := by
  intro m _
  exact ⟨0, fun n _ => by simp⟩

theorem sublinear_add {k₁ k₂ : Nat → Nat} (h₁ : Sublinear k₁) (h₂ : Sublinear k₂) :
    Sublinear (fun n => k₁ n + k₂ n) := by
  intro m hm
  have hm2 : 0 < 2 * m := by omega
  obtain ⟨N₁, hN₁⟩ := h₁ (2 * m) hm2
  obtain ⟨N₂, hN₂⟩ := h₂ (2 * m) hm2
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left N₁ N₂) hn
  have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_right N₁ N₂) hn
  have b1 := hN₁ n hn1
  have b2 := hN₂ n hn2
  have hsum : 2 * (m * (k₁ n + k₂ n)) ≤ 2 * n := by
    have hmul : 2 * (m * (k₁ n + k₂ n)) = 2 * m * k₁ n + 2 * m * k₂ n := by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  dsimp only
  omega

theorem sublinear_scale_arg {k : Nat → Nat} (hk : Sublinear k) (r : Nat) (hr : 0 < r) :
    Sublinear (fun n => k (r * n)) := by
  intro m hm
  have hmr : 0 < m * r := Nat.mul_pos hm hr
  obtain ⟨N, hN⟩ := hk (m * r) hmr
  refine ⟨N, fun n hn => ?_⟩
  have hrn : N ≤ r * n := by
    calc N ≤ n := hn
      _ = 1 * n := (Nat.one_mul n).symm
      _ ≤ r * n := Nat.mul_le_mul_right n hr
  have hb := hN (r * n) hrn
  have heq : m * r * k (r * n) = r * (m * k (r * n)) := by
    rw [Nat.mul_comm m r, Nat.mul_assoc]
  rw [heq] at hb
  exact Nat.le_of_mul_le_mul_left hb hr

/-- **Asymptotic preorder (`AsympLe`)** in a preordered commutative monoid `M`
with respect to a growth unit `u`:
`a ≲_u b` iff there exists a sublinear slack `k(n) = o(n)` such that
`n • a ≤ n • b + k(n) • u` for all `n`. -/
def AsympLe (M : PreorderedAddCommMonoid) (u a b : M.Carrier) : Prop :=
  ∃ k : Nat → Nat, Sublinear k ∧
    ∀ n : Nat, M.le (M.nsmul n a) (M.add (M.nsmul n b) (M.nsmul (k n) u))

theorem asympLe_of_le (M : PreorderedAddCommMonoid) (u : M.Carrier) {a b : M.Carrier}
    (h : M.le a b) : AsympLe M u a b := by
  refine ⟨fun _ => 0, sublinear_zero, fun n => ?_⟩
  rw [M.nsmul_zero, M.add_zero]
  exact M.nsmul_mono n h

theorem asympLe_refl (M : PreorderedAddCommMonoid) (u a : M.Carrier) :
    AsympLe M u a a :=
  asympLe_of_le M u (M.le_refl a)

theorem asympLe_trans (M : PreorderedAddCommMonoid) (u : M.Carrier) {a b c : M.Carrier}
    (hab : AsympLe M u a b) (hbc : AsympLe M u b c) : AsympLe M u a c := by
  obtain ⟨k₁, hk₁, h1⟩ := hab
  obtain ⟨k₂, hk₂, h2⟩ := hbc
  refine ⟨fun n => k₂ n + k₁ n, sublinear_add hk₂ hk₁, fun n => ?_⟩
  have s1 := h1 n
  have s2 := M.add_le_add (h2 n) (M.le_refl (M.nsmul (k₁ n) u))
  have hstep := M.le_trans s1 s2
  rw [M.add_assoc, ← M.nsmul_add] at hstep
  exact hstep

theorem asympLe_add (M : PreorderedAddCommMonoid) (u : M.Carrier) {a b c d : M.Carrier}
    (hab : AsympLe M u a b) (hcd : AsympLe M u c d) :
    AsympLe M u (M.add a c) (M.add b d) := by
  obtain ⟨k₁, hk₁, h1⟩ := hab
  obtain ⟨k₂, hk₂, h2⟩ := hcd
  refine ⟨fun n => k₁ n + k₂ n, sublinear_add hk₁ hk₂, fun n => ?_⟩
  rw [M.nsmul_add_distrib, M.nsmul_add_distrib, M.nsmul_add]
  have hsum := M.add_le_add (h1 n) (h2 n)
  have hrearr :
      M.add (M.add (M.nsmul n b) (M.nsmul (k₁ n) u))
            (M.add (M.nsmul n d) (M.nsmul (k₂ n) u)) =
      M.add (M.add (M.nsmul n b) (M.nsmul n d))
            (M.add (M.nsmul (k₁ n) u) (M.nsmul (k₂ n) u)) := by
    rw [M.add_assoc, M.add_assoc]
    congr 1
    rw [← M.add_assoc (M.nsmul (k₁ n) u), M.add_comm (M.nsmul (k₁ n) u) (M.nsmul n d),
        M.add_assoc]
  rw [← hrearr]
  exact hsum

theorem asympLe_nsmul (M : PreorderedAddCommMonoid) (u : M.Carrier) (r : Nat)
    {a b : M.Carrier} (h : AsympLe M u a b) :
    AsympLe M u (M.nsmul r a) (M.nsmul r b) := by
  cases r with
  | zero =>
    rw [M.nsmul_zero, M.nsmul_zero]
    exact asympLe_refl M u M.zero
  | succ r =>
    obtain ⟨k, hk, hle⟩ := h
    refine ⟨fun n => k ((r + 1) * n), sublinear_scale_arg hk (r + 1) (Nat.succ_pos r), fun n => ?_⟩
    rw [← M.nsmul_mul, ← M.nsmul_mul]
    exact hle ((r + 1) * n)

/-!
## Part 2: Monotone Additive Spectral Functionals (`SpectralPoint`) & Separation
-/

/-- A point in the Strassen asymptotic spectrum of `M`:
a monotone additive functional `φ : M.Carrier → Nat`. -/
structure SpectralPoint (M : PreorderedAddCommMonoid) where
  toFun : M.Carrier → Nat
  map_zero : toFun M.zero = 0
  map_add : ∀ x y, toFun (M.add x y) = toFun x + toFun y
  mono : ∀ {x y}, M.le x y → toFun x ≤ toFun y

theorem SpectralPoint.map_nsmul {M : PreorderedAddCommMonoid} (φ : SpectralPoint M) :
    ∀ (n : Nat) (x : M.Carrier), φ.toFun (M.nsmul n x) = n * φ.toFun x
  | 0, _ => by rw [M.nsmul_zero, φ.map_zero, Nat.zero_mul]
  | n + 1, x => by
      rw [M.nsmul_succ, φ.map_add, φ.map_nsmul n x, Nat.succ_mul]

/-- **Spectral soundness theorem**: every monotone additive spectral point `φ`
respects the asymptotic preorder (`AsympLe M u a b → φ(a) ≤ φ(b)`). -/
theorem spectral_soundness {M : PreorderedAddCommMonoid} (φ : SpectralPoint M)
    {u a b : M.Carrier} (h : AsympLe M u a b) : φ.toFun a ≤ φ.toFun b := by
  by_cases hlt : φ.toFun b < φ.toFun a
  · exfalso
    obtain ⟨k, hk, hle⟩ := h
    have hm_pos : 0 < φ.toFun u + 1 := Nat.succ_pos _
    obtain ⟨N, hN⟩ := hk (φ.toFun u + 1) hm_pos
    let n := max N 1
    have hn_ge_N : N ≤ n := Nat.le_max_left N 1
    have hn_pos : 1 ≤ n := Nat.le_max_right N 1
    have hbound := hN n hn_ge_N
    have hstep := φ.mono (hle n)
    rw [φ.map_add, φ.map_nsmul, φ.map_nsmul, φ.map_nsmul] at hstep
    -- We have: (φ u + 1) * k n ≤ n, hence k n * φ u < n (since n ≥ 1)
    have hku_lt_n : k n * φ.toFun u < n := by
      have hexp : (φ.toFun u + 1) * k n = k n * φ.toFun u + k n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      rw [hexp] at hbound
      cases hkn : k n with
      | zero => simp only [Nat.zero_mul]; omega
      | succ t => rw [hkn] at hbound; omega
    -- Also n * (φ b + 1) ≤ n * φ a
    have hgap : n * φ.toFun b + n ≤ n * φ.toFun a := by
      have h1 : φ.toFun b + 1 ≤ φ.toFun a := hlt
      have h2 := Nat.mul_le_mul_left n h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      exact h2
    omega
  · omega

/-- **Spectral separation theorem (`not_asympLe_of_spectral_witness`)**:
exhibiting any spectral point `φ` with `φ(b) < φ(a)` refutes `AsympLe M u a b`. -/
theorem not_asympLe_of_spectral_witness {M : PreorderedAddCommMonoid} {u a b : M.Carrier}
    (hWitness : ∃ φ : SpectralPoint M, φ.toFun b < φ.toFun a) :
    ¬ AsympLe M u a b := by
  rintro hLe
  obtain ⟨φ, hlt⟩ := hWitness
  have hle := spectral_soundness φ hLe
  omega

/-!
## Part 3: Abstract Wire-Routing Monoid & Multi-Hop Path Induction
-/

/-- Abstract wire-routing monoid on site type `V`, directly extrapolating
`Classes.boolEdgeWire` and `Classes.wire_le_wire_add_wire`
(`ForMathlib/AsymptoticSpectrum/Tensor/Classes.lean` lines 196–202). -/
structure WireMonoid (V : Type) extends PreorderedAddCommMonoid where
  wire : V → V → Carrier
  wire_self_le_zero : ∀ p, le (wire p p) zero
  wire_le_add : ∀ p q r, le (wire p r) (add (wire p q) (wire q r))

namespace WireMonoid

variable {V : Type} (W : WireMonoid V)

/-- Sum of wires along a multi-hop intermediate route `p → q₁ → ... → q_k → r`. -/
def pathWire (p : V) : List V → V → W.Carrier
  | [], r => W.wire p r
  | q :: qs, r => W.add (W.wire p q) (pathWire q qs r)

/-- **Multi-hop wire-routing induction (`wire_le_path`)**:
any direct wire `p → r` is simulated by any multi-hop path `p → q₁ → ... → q_k → r`. -/
theorem wire_le_path (p r : V) : ∀ (mid : List V),
    W.le (W.wire p r) (W.pathWire p mid r)
  | [] => W.le_refl (W.wire p r)
  | q :: qs => by
      simp only [pathWire]
      have h1 := W.wire_le_add p q r
      have h2 := W.add_le_add (W.le_refl (W.wire p q)) (wire_le_path q r qs)
      exact W.le_trans h1 h2

/-- Multi-copy multi-hop routing bound (`n • wire p r ≤ n • pathWire p mid r`). -/
theorem nsmul_wire_le_path (n : Nat) (p r : V) (mid : List V) :
    W.le (W.toPreorderedAddCommMonoid.nsmul n (W.wire p r))
         (W.toPreorderedAddCommMonoid.nsmul n (W.pathWire p mid r)) :=
  W.toPreorderedAddCommMonoid.nsmul_mono n (W.wire_le_path p r mid)

/-- Sum of `n`-copy relocation wires `∑_{v ∈ Q} n • wire (y v) (y' v)`. -/
def wireSum (n : Nat) (y y' : V → V) : List V → W.Carrier
  | [] => W.zero
  | v :: vs => W.add (W.toPreorderedAddCommMonoid.nsmul n (W.wire (y v) (y' v)))
                     (wireSum n y y' vs)

/-- **Multi-site push relocation bound**, extrapolating the structure of
`exists_push_le_push_add_sum_boolEdgeWire` (`Classes.lean` lines 204–225):
if updating a single site `v` costs at most `n • wire (y v) (y' v)` and updates
compose along a finite support list `Q`, then the net relocation cost is bounded
by `wireSum n y y' Q`. -/
theorem push_relocation_bound [DecidableEq V]
    (cost : (V → V) → W.Carrier) (n : Nat)
    (hSingle : ∀ (f : V → V) (v target : V),
      W.le (cost (fun u => if u = v then target else f u))
           (W.add (cost f) (W.toPreorderedAddCommMonoid.nsmul n (W.wire (f v) target))))
    (hStep : ∀ (y y' : V → V) (v : V) (vs : List V),
      v ∉ vs →
      ∀ u, (if u ∈ v :: vs then y' u else y u) =
           (if u = v then y' v else (if u ∈ vs then y' u else y u))) :
    ∀ (Q : List V), Q.Nodup → ∀ (y y' : V → V),
      W.le (cost (fun u => if u ∈ Q then y' u else y u))
           (W.add (cost y) (W.wireSum n y y' Q))
  | [], _, y, _ => by
      simp only [List.not_mem_nil, ↓reduceIte, wireSum, W.add_zero]
      exact W.le_refl (cost y)
  | v :: vs, hNodup, y, y' => by
      have hv_not : v ∉ vs := (List.nodup_cons.mp hNodup).1
      have hvs_nodup : vs.Nodup := (List.nodup_cons.mp hNodup).2
      have ih := push_relocation_bound cost n hSingle hStep vs hvs_nodup y y'
      let f : V → V := fun u => if u ∈ vs then y' u else y u
      have hf_eq : (fun u => if u ∈ v :: vs then y' u else y u) =
          (fun u => if u = v then y' v else f u) := funext (hStep y y' v vs hv_not)
      have hfv : f v = y v := by simp [f, hv_not]
      rw [hf_eq]
      have h1 := hSingle f v (y' v)
      rw [hfv] at h1
      have h2 := W.add_le_add ih (W.le_refl (W.toPreorderedAddCommMonoid.nsmul n (W.wire (y v) (y' v))))
      have h3 := W.le_trans h1 h2
      simp only [wireSum]
      have hrearr :
          W.add (W.add (cost y) (W.wireSum n y y' vs))
                (W.toPreorderedAddCommMonoid.nsmul n (W.wire (y v) (y' v))) =
          W.add (cost y)
                (W.add (W.toPreorderedAddCommMonoid.nsmul n (W.wire (y v) (y' v)))
                       (W.wireSum n y y' vs)) := by
        rw [W.add_assoc, W.add_comm (W.wireSum n y y' vs)]
      rw [← hrearr]
      exact h3

end WireMonoid

/-!
## Part 4: Multiplicative Height-Bound `MassCone` (`Mass.lean` Extrapolation)
-/

/-- Abstract ring with a subadditive, submultiplicative `Nat`-valued height seminorm,
extrapolating `Tensor.ValuedDomainWithHeight` (`ForMathlib/AsymptoticSpectrum/Tensor/Scalars.lean`). -/
structure HeightRing where
  R : Type
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  height : R → Nat
  height_zero : height zero = 0
  height_one : height one ≤ 1
  height_add_le : ∀ x y, height (add x y) ≤ height x + height y
  height_mul_le : ∀ x y, height (mul x y) ≤ height x * height y

namespace HeightRing

variable (H : HeightRing)

/-- Sum of `Nat` values in a list. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_append : ∀ (a b : List Nat), sumNat (a ++ b) = sumNat a + sumNat b
  | [], b => by simp [sumNat]
  | x :: xs, b => by simp [sumNat, sumNat_append xs b, Nat.add_assoc]

/-- Sum of elements in `H.R`. -/
def sumR : List H.R → H.R
  | [] => H.zero
  | x :: xs => H.add x (sumR xs)

/-- Total mass `∑_s height (μ s)` of a weighted sample list `μ : List H.R`. -/
def totalMass (μ : List H.R) : Nat :=
  sumNat (μ.map H.height)

/-- Multiplicative mass bound (`totalMass μ ≤ B`), exact exponential-free
counterpart of `Tensor.LogMassLE` (`∑ height(μ s) ≤ exp h`). -/
def MassLE (μ : List H.R) (B : Nat) : Prop :=
  H.totalMass μ ≤ B

/-- Scale every sample in `ν` on the left by `x`. -/
def scaleList (x : H.R) : List H.R → List H.R
  | [] => []
  | y :: ys => H.mul x y :: scaleList x ys

/-- Kronecker product of two sample weight lists (`μ ⊠ ν`). -/
def kronList : List H.R → List H.R → List H.R
  | [], _ => []
  | x :: xs, ν => H.scaleList x ν ++ kronList xs ν

/-- `n`-fold Kronecker power `μ^{⊠ n}`. -/
def kronPow (μ : List H.R) : Nat → List H.R
  | 0 => [H.one]
  | n + 1 => H.kronList (kronPow μ n) μ

theorem totalMass_append (μ ν : List H.R) :
    H.totalMass (μ ++ ν) = H.totalMass μ + H.totalMass ν := by
  unfold totalMass
  rw [List.map_append, sumNat_append]

theorem totalMass_scaleList_le (x : H.R) : ∀ (ν : List H.R),
    H.totalMass (H.scaleList x ν) ≤ H.height x * H.totalMass ν
  | [] => by simp [scaleList, totalMass, sumNat]
  | y :: ys => by
      simp only [scaleList, totalMass, List.map_cons, sumNat]
      have h1 := H.height_mul_le x y
      have h2 := totalMass_scaleList_le x ys
      unfold totalMass at h2
      rw [Nat.mul_add]
      omega

/-- Submultiplicativity of total height mass under Kronecker product:
`totalMass (μ ⊠ ν) ≤ totalMass μ * totalMass ν`. -/
theorem totalMass_kron_le : ∀ (μ ν : List H.R),
    H.totalMass (H.kronList μ ν) ≤ H.totalMass μ * H.totalMass ν
  | [], _ => by simp [kronList, totalMass, sumNat]
  | x :: xs, ν => by
      simp only [kronList]
      rw [H.totalMass_append]
      have h1 := H.totalMass_scaleList_le x ν
      have h2 := totalMass_kron_le xs ν
      simp only [totalMass, List.map_cons, sumNat] at h1 h2 ⊢
      rw [Nat.add_mul]
      omega

/-- **`mass_mul`** (exact counterpart of `Tensor.LogMassLE.kron`, `Mass.lean` lines 14–20):
`MassLE μ B₁ → MassLE ν B₂ → MassLE (μ ⊠ ν) (B₁ * B₂)`. -/
theorem mass_mul {μ ν : List H.R} {B₁ B₂ : Nat}
    (hμ : H.MassLE μ B₁) (hν : H.MassLE ν B₂) :
    H.MassLE (H.kronList μ ν) (B₁ * B₂) := by
  unfold MassLE at *
  have h1 := H.totalMass_kron_le μ ν
  have h2 := Nat.mul_le_mul hμ hν
  exact Nat.le_trans h1 h2

theorem mass_one : H.MassLE [H.one] 1 := by
  unfold MassLE totalMass
  simp only [List.map_cons, List.map_nil, sumNat, Nat.add_zero]
  exact H.height_one

/-- **`mass_pow`**: `n`-fold Kronecker power preserves multiplicative mass bounds (`B^n`). -/
theorem mass_pow {μ : List H.R} {B : Nat} (hμ : H.MassLE μ B) :
    ∀ n : Nat, H.MassLE (H.kronPow μ n) (B ^ n)
  | 0 => by
      simp only [kronPow, Nat.pow_zero]
      exact H.mass_one
  | n + 1 => by
      simp only [kronPow, Nat.pow_succ]
      exact H.mass_mul (mass_pow hμ n) hμ

/-- Height of a list sum is bounded by `totalMass` (subadditivity induction). -/
theorem height_sumR_le_totalMass : ∀ (μ : List H.R), H.height (H.sumR μ) ≤ H.totalMass μ
  | [] => by simp [sumR, totalMass, sumNat, H.height_zero]
  | x :: xs => by
      simp only [sumR, totalMass, List.map_cons, sumNat]
      have h1 := H.height_add_le x (H.sumR xs)
      have h2 := height_sumR_le_totalMass xs
      unfold totalMass at h2
      omega

/-- Filtering a sample list by any Boolean predicate can only decrease `totalMass`. -/
theorem totalMass_filter_le (p : H.R → Bool) : ∀ (μ : List H.R),
    H.totalMass (μ.filter p) ≤ H.totalMass μ
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := totalMass_filter_le p xs
      simp only [List.filter_cons]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte, totalMass, List.map_cons, sumNat] at ih ⊢
        omega
      · simp only [↓reduceIte, totalMass, List.map_cons, sumNat] at ih ⊢
        omega

/-- **`dot_bound`** (exact counterpart of `LogMassLE.height_dotProduct_le`, `Mass.lean` lines 44–55):
for any sample lists `μ, ν` bounded by `B₁, B₂` and any Boolean box-filter `E`
on their Kronecker products, the height of the filtered bilinear contraction sum is `≤ B₁ * B₂`. -/
theorem dot_bound {μ ν : List H.R} {B₁ B₂ : Nat}
    (hμ : H.MassLE μ B₁) (hν : H.MassLE ν B₂) (E : H.R → Bool) :
    H.height (H.sumR ((H.kronList μ ν).filter E)) ≤ B₁ * B₂ := by
  have h1 := H.height_sumR_le_totalMass ((H.kronList μ ν).filter E)
  have h2 := H.totalMass_filter_le E (H.kronList μ ν)
  have h3 := H.mass_mul hμ hν
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

/-- Abstract `MassCone` over a preordered monoid `M` and `HeightRing H`
(extrapolating `Classes.logMassBounds` in `Mass.lean` lines 23–27):
pairs `(a, B)` witnessed by a sample list `μ` representing `a` with `MassLE μ B`. -/
def MassCone (M : PreorderedAddCommMonoid) (repr : List H.R → M.Carrier)
    (a : M.Carrier) (B : Nat) : Prop :=
  ∃ μ : List H.R, repr μ = a ∧ H.MassLE μ B

theorem massCone_zero {M : PreorderedAddCommMonoid} {repr : List H.R → M.Carrier}
    (hZero : repr [H.one] = M.zero) :
    H.MassCone M repr M.zero 1 :=
  ⟨[H.one], hZero, H.mass_one⟩

theorem massCone_add {M : PreorderedAddCommMonoid} {repr : List H.R → M.Carrier}
    (hKron : ∀ μ ν, repr (H.kronList μ ν) = M.add (repr μ) (repr ν))
    {a b : M.Carrier} {B₁ B₂ : Nat}
    (ha : H.MassCone M repr a B₁) (hb : H.MassCone M repr b B₂) :
    H.MassCone M repr (M.add a b) (B₁ * B₂) := by
  obtain ⟨μ, rfl, hμ⟩ := ha
  obtain ⟨ν, rfl, hν⟩ := hb
  exact ⟨H.kronList μ ν, hKron μ ν, H.mass_mul hμ hν⟩

end HeightRing

/-!
## Part 5: Concrete Non-Vacuous Witnesses
-/

section ConcreteWitnesses

/-- Concrete preordered commutative monoid `(Nat × Nat, +, ≤_coord)`. -/
def natPairMonoid : PreorderedAddCommMonoid where
  Carrier := Nat × Nat
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  le a b := a.1 ≤ b.1 ∧ a.2 ≤ b.2
  add_assoc _ _ _ := Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
  add_comm _ _ := Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _)
  zero_add _ := Prod.ext (Nat.zero_add _) (Nat.zero_add _)
  add_zero _ := Prod.ext (Nat.add_zero _) (Nat.add_zero _)
  le_refl _ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans h1 h2 := ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
  add_le_add h1 h2 := ⟨Nat.add_le_add h1.1 h2.1, Nat.add_le_add h1.2 h2.2⟩

/-- First-coordinate projection is a `SpectralPoint` on `natPairMonoid`. -/
def fstSpectralPoint : SpectralPoint natPairMonoid where
  toFun p := p.1
  map_zero := rfl
  map_add _ _ := rfl
  mono h := h.1

/-- Concrete spectral separation witness: `(3, 1)` is NOT asymptotically `≤ (2, 5)`
relative to unit `(1, 1)`, certified by `fstSpectralPoint`. -/
theorem natPair_spectral_separation :
    ¬ AsympLe natPairMonoid (1, 1) (3, 1) (2, 5) :=
  not_asympLe_of_spectral_witness ⟨fstSpectralPoint, by decide⟩

/-- Concrete `WireMonoid` on `Fin 3` with exact 1D Manhattan wire cost `|p - q|`. -/
def fin3WireMonoid : WireMonoid (Fin 3) where
  Carrier := Nat
  zero := 0
  add := Nat.add
  le := Nat.le
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  add_le_add := Nat.add_le_add
  wire p q := Int.natAbs ((p.val : Int) - (q.val : Int))
  wire_self_le_zero p := by
    have : ((p.val : Int) - (p.val : Int)) = 0 := by omega
    rw [this]
    exact Nat.le_refl 0
  wire_le_add p q r := by
    have h := Int.natAbs_add_le ((p.val : Int) - (q.val : Int)) ((q.val : Int) - (r.val : Int))
    have heq : ((p.val : Int) - (q.val : Int)) + ((q.val : Int) - (r.val : Int)) =
        (p.val : Int) - (r.val : Int) := by omega
    rw [heq] at h
    exact h

/-- Concrete `HeightRing` witness on `Int` with `height := Int.natAbs`. -/
def intHeightRing : HeightRing where
  R := Int
  zero := 0
  one := 1
  add x y := x + y
  mul x y := x * y
  height := Int.natAbs
  height_zero := rfl
  height_one := Nat.le_refl 1
  height_add_le x y := Int.natAbs_add_le x y
  height_mul_le x y := by rw [Int.natAbs_mul]; exact Nat.le_refl _

/-- Concrete witness of `dot_bound` in `intHeightRing` on `μ = [2, -3]` (`B₁ = 5`)
and `ν = [-1, 4]` (`B₂ = 5`), yielding contraction height `≤ 25`. -/
theorem intHeightRing_dot_witness (E : Int → Bool) :
    let μ : List Int := [2, -3]
    let ν : List Int := [-1, 4]
    intHeightRing.height (intHeightRing.sumR ((intHeightRing.kronList μ ν).filter E)) ≤ 25 := by
  intro μ ν
  exact intHeightRing.dot_bound (μ := μ) (ν := ν) (B₁ := 5) (B₂ := 5)
    (Nat.le_refl 5) (Nat.le_refl 5) E

end ConcreteWitnesses

#print axioms sublinear_add
#print axioms sublinear_scale_arg
#print axioms asympLe_of_le
#print axioms asympLe_refl
#print axioms asympLe_trans
#print axioms asympLe_add
#print axioms asympLe_nsmul
#print axioms spectral_soundness
#print axioms not_asympLe_of_spectral_witness
#print axioms WireMonoid.wire_le_path
#print axioms WireMonoid.nsmul_wire_le_path
#print axioms WireMonoid.push_relocation_bound
#print axioms HeightRing.totalMass_kron_le
#print axioms HeightRing.mass_mul
#print axioms HeightRing.mass_pow
#print axioms HeightRing.dot_bound
#print axioms HeightRing.massCone_zero
#print axioms HeightRing.massCone_add
#print axioms natPair_spectral_separation
#print axioms intHeightRing_dot_witness

end MathCan.GLNAsymptoticPreorder
