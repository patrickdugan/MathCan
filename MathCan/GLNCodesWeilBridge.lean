import Init
import MathCan.RHMainLogic

/-!
# GLN Codes–Weil Bridge, Critical-Line Collapse & Discrete Parseval (`Init`-only)

Extrapolates:
1. `constantterm/gln`: `GaussianModel/Foundations/Defs/Code.lean`,
   `GaussianModel/Foundations/RiemannHypothesisAndCodes.lean`, and
   `GaussianModel/Foundations/Assembly/CriticalLine.lean` (`IsXi.re_eq`);
2. Explicit propositional and structural comparison with
   `MathCan.RHMainLogic.OpenLiteratureProxy` (the prior RHD-03 route);
3. Exact critical-line symmetry collapse (`2 * Re s ≤ 1` + reflection `1 - conj s`
   symmetry implies `2 * Re s = 1`) over exact integers and exact rationals;
4. Discrete finite-flow Weil positivity, exact Lagrange identity & Cauchy–Schwarz
   square-root cancellation (`(∑ a_i)^2 ≤ N * ∑ a_i^2`), exact character
   orthogonality & Parseval identity on `Z / N Z` (with concrete Gaussian-integer
   `Z[i]` witness at `N = 4`), and discrete prime-code congruence stability.
-/

namespace MathCan.GLNCodesWeilBridge

/-!
## Part 1: Propositional Comparison Between RHD-03 and GLN's Codes → Weil → RH Route
-/

/-- Abstract propositional interface of `constantterm/gln`'s `World + Code → Weil → CriticalLine`
architecture (`Defs/Code.lean`, `RiemannHypothesisAndCodes.lean`, `Assembly/CriticalLine.lean`). -/
structure GLNCodesInterface
    (HasWorld HasCode CodeLipschitz CodeFaithful CodesGiveWeilHyp : Prop) : Prop where
  hasWorld : HasWorld
  hasCode : HasCode
  lipschitz : CodeLipschitz
  faithful : CodeFaithful
  codesGiveWeil : CodesGiveWeilHyp

/-- Composing `constantterm/gln`'s conditional architecture yields `CriticalLine`
from its explicit premises (`World`, `Code`, `Lipschitz`, `Faithful`, `CodesGiveWeil`)
and bridge maps (`CodesGiveWeil → WeilBound → CriticalLine`). -/
theorem gln_codes_route_implies_critical_line
    {HasWorld HasCode CodeLipschitz CodeFaithful CodesGiveWeilHyp WeilIneq WeilBound CriticalLine : Prop}
    (I : GLNCodesInterface HasWorld HasCode CodeLipschitz CodeFaithful CodesGiveWeilHyp)
    (codes_to_weil : HasWorld → HasCode → CodeLipschitz → CodeFaithful → CodesGiveWeilHyp → WeilIneq)
    (weil_to_bound : WeilIneq → WeilBound)
    (bound_to_line : WeilBound → CriticalLine) : CriticalLine :=
  bound_to_line (weil_to_bound
    (codes_to_weil I.hasWorld I.hasCode I.lipschitz I.faithful I.codesGiveWeil))

/-- Exact propositional comparison with `MathCan.RHMainLogic.OpenLiteratureProxy`:
while `OpenLiteratureProxy Row RecTExists` collapses to the 2-component conjunction
`Row ∧ RecTExists` (via `MathCan.RHMainLogic.open_literature_is_row_and_recT`),
`GLNCodesInterface` factors the analytic-number-theoretic burden into a 5-component
conjunction of structural (`HasWorld`, `HasCode`), regularity (`CodeLipschitz`),
injectivity (`CodeFaithful`), and code-to-Weil (`CodesGiveWeilHyp`) hypotheses. -/
theorem gln_interface_equiv_conj
    (HasWorld HasCode CodeLipschitz CodeFaithful CodesGiveWeilHyp : Prop) :
    GLNCodesInterface HasWorld HasCode CodeLipschitz CodeFaithful CodesGiveWeilHyp ↔
      HasWorld ∧ HasCode ∧ CodeLipschitz ∧ CodeFaithful ∧ CodesGiveWeilHyp := by
  constructor
  · intro I
    exact ⟨I.hasWorld, I.hasCode, I.lipschitz, I.faithful, I.codesGiveWeil⟩
  · rintro ⟨hW, hC, hL, hF, hG⟩
    exact ⟨hW, hC, hL, hF, hG⟩

/-- Direct bridge linking `MathCan.RHMainLogic.OpenLiteratureProxy` (RHD-03) and
`GLNCodesInterface`: any RHD-03 supply of `(Row, RecTExists)` that induces a
GLN code interface feeds directly into both the RHD-03 route and the GLN route. -/
theorem rhd03_to_gln_route_bridge
    {Row RecTExists HasWorld HasCode CodeLipschitz CodeFaithful CodesGiveWeilHyp
     VWin EveryCharacter WeilIneq WeilBound CriticalLine : Prop}
    (O : MathCan.RHMainLogic.OpenLiteratureProxy Row RecTExists)
    (rhd_to_gln : Row ∧ RecTExists →
      GLNCodesInterface HasWorld HasCode CodeLipschitz CodeFaithful CodesGiveWeilHyp)
    (windowOfRow : Row → VWin)
    (everyOfLit : MathCan.RHMainLogic.OpenLiteratureProxy Row RecTExists → VWin → EveryCharacter)
    (lineOfEvery : EveryCharacter → CriticalLine)
    (codes_to_weil : HasWorld → HasCode → CodeLipschitz → CodeFaithful → CodesGiveWeilHyp → WeilIneq)
    (weil_to_bound : WeilIneq → WeilBound)
    (bound_to_line : WeilBound → CriticalLine) :
    CriticalLine ∧ CriticalLine := by
  have hPair : Row ∧ RecTExists :=
    (MathCan.RHMainLogic.open_literature_is_row_and_recT Row RecTExists).mp O
  have hRHD : CriticalLine :=
    MathCan.RHMainLogic.final_rh_route_from_supplied_mathematical_bridges
      hPair.1 hPair.2 windowOfRow everyOfLit lineOfEvery
  have hGLN : CriticalLine :=
    gln_codes_route_implies_critical_line (rhd_to_gln hPair)
      codes_to_weil weil_to_bound bound_to_line
  exact ⟨hRHD, hGLN⟩

/-- Toy discrete flow predicate modeling `Code.Lipschitz` and `Code.Faithful`
for `A : Int → Int` on `Z` with shift step `p = 1` and zero-position subgroup `U = Int`. -/
def ToyLipschitz (A : Int → Int) : Prop :=
  ∃ C : Int, 0 ≤ C ∧ ∀ z : Int, Int.natAbs (A (z + 1) - A z) ≤ C.toNat

def ToyFaithful (A : Int → Int) : Prop :=
  ∀ u : Int, (∀ z : Int, A (z + u) = A z) → u = 0

/-- Logical independence witness 1: a constant code is `ToyLipschitz` (with `C = 0`)
but NOT `ToyFaithful` (every shift fixes `A`). -/
theorem toy_lipschitz_not_faithful :
    ∃ A : Int → Int, ToyLipschitz A ∧ ¬ ToyFaithful A := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · exact ⟨0, Int.le_refl 0, fun _ => Nat.le_refl 0⟩
  · intro hF
    have h1 : (1 : Int) = 0 := hF 1 (fun _ => rfl)
    omega

/-- Logical independence witness 2: `A(z) = z * z` is `ToyFaithful`
(if `(z + u)^2 = z^2` for all `z`, setting `z = 0` gives `u^2 = 0`, so `u = 0`)
but NOT `ToyLipschitz` (its step difference `|2z + 1|` is unbounded). -/
theorem toy_faithful_not_lipschitz :
    ∃ A : Int → Int, ToyFaithful A ∧ ¬ ToyLipschitz A := by
  refine ⟨fun z => z * z, ?_, ?_⟩
  · intro u hu
    have h0 := hu 0
    simp only [Int.zero_add, Int.mul_zero] at h0
    have h1 := hu 1
    dsimp at h1
    have hsq : (1 + u) * (1 + u) = 1 + 2 * u + u * u := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    rw [hsq, h0] at h1
    omega
  · rintro ⟨C, hC, hLip⟩
    have hz := hLip C
    dsimp at hz
    have hdiff : (C + 1) * (C + 1) - C * C = 2 * C + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    rw [hdiff] at hz
    omega

/-!
## Part 2: Exact Critical-Line Symmetry Collapse (`Assembly/CriticalLine.lean`)
-/

/-- Pure integer core of `IsXi.re_eq`: any zero predicate bounded by `2 * x ≤ S`
and invariant under the reflection `x ↦ S - x` collapses strictly to `2 * x = S`. -/
theorem critical_line_symmetry_collapse_int
    (S : Int) (ZeroPred : Int → Prop)
    (hHalf : ∀ x, ZeroPred x → 2 * x ≤ S)
    (hSymm : ∀ x, ZeroPred x → ZeroPred (S - x))
    (x : Int) (hx : ZeroPred x) : 2 * x = S := by
  have h1 := hHalf x hx
  have h2 := hHalf (S - x) (hSymm x hx)
  omega

/-- Exact rational coordinate `num / den` (`den > 0`). -/
structure RatCoord where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Exact reflection `q ↦ 1 - q` preserving denominator. -/
def RatCoord.reflect (q : RatCoord) : RatCoord :=
  ⟨(q.den : Int) - q.num, q.den, q.den_pos⟩

theorem RatCoord.reflect_reflect (q : RatCoord) : q.reflect.reflect = q := by
  cases q with
  | mk num den den_pos =>
    unfold RatCoord.reflect
    simp only [RatCoord.mk.injEq, and_true]
    omega

/-- Exact rational critical-line collapse: `Re s ≤ 1/2` plus `1 - Re s` symmetry
forces `Re s = 1/2` (`2 * num = den`). -/
theorem critical_line_symmetry_collapse_rat
    (ZeroPred : RatCoord → Prop)
    (hHalf : ∀ q, ZeroPred q → 2 * q.num ≤ (q.den : Int))
    (hSymm : ∀ q, ZeroPred q → ZeroPred q.reflect)
    (q : RatCoord) (hq : ZeroPred q) : 2 * q.num = (q.den : Int) := by
  have h1 := hHalf q hq
  have h2 := hHalf q.reflect (hSymm q hq)
  dsimp [RatCoord.reflect] at h2
  omega

/-- Exact rational-coordinate complex point `s = re + i * im`. -/
structure ComplexRatCoord where
  re : RatCoord
  im : RatCoord

/-- Functional-equation reflection `s ↦ 1 - conj s = (1 - re) + i * im`,
matching `Assembly/CriticalLine.lean` line 24 (`1 - conj s`). -/
def ComplexRatCoord.oneMinusConj (s : ComplexRatCoord) : ComplexRatCoord :=
  ⟨s.re.reflect, s.im⟩

/-- Exact algebraic model of `GaussianFoundations.Statement.Hecke.IsXi` +
`RiemannHypothesisForCharacter`: right-half-plane nonvanishing (`Re s > 1/2 → ξ s ≠ 0`)
and functional-equation zero symmetry (`ξ s = 0 → ξ (1 - conj s) = 0`). -/
structure IsXiExact (ξ : ComplexRatCoord → Int) : Prop where
  nonvanishing_right : ∀ s, (s.re.den : Int) < 2 * s.re.num → ξ s ≠ 0
  symm_zero : ∀ s, ξ s = 0 → ξ s.oneMinusConj = 0

/-- Exact `Init`-only counterpart of `IsXi.re_eq` (`Assembly/CriticalLine.lean` lines 19–26):
every zero of `ξ` lies strictly on the critical line `Re s = 1/2` (`2 * s.re.num = s.re.den`). -/
theorem isXi_re_eq_exact {ξ : ComplexRatCoord → Int} (h : IsXiExact ξ)
    (s : ComplexRatCoord) (hz : ξ s = 0) :
    2 * s.re.num = (s.re.den : Int) := by
  have hle : ∀ t, ξ t = 0 → 2 * t.re.num ≤ (t.re.den : Int) := by
    intro t ht
    by_cases hgt : (t.re.den : Int) < 2 * t.re.num
    · exfalso
      exact h.nonvanishing_right t hgt ht
    · omega
  have h1 := hle s hz
  have h2 := hle s.oneMinusConj (h.symm_zero s hz)
  dsimp [ComplexRatCoord.oneMinusConj, RatCoord.reflect] at h2
  omega

/-!
## Part 3: Exact Lagrange Identity & Discrete Cauchy–Schwarz Square-Root Cancellation
-/

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotList xs ys

/-- Cross-term quadratic sum `∑_i (x * y_i - y * x_i)^2` used in the inductive Lagrange identity. -/
def crossSqList (x y : Int) : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (x * b - y * a) * (x * b - y * a) + crossSqList x y as bs

/-- Exact Lagrange residue `∑_{i < j} (a_i b_j - a_j b_i)^2`. -/
def lagrangeResidue : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => crossSqList x y xs ys + lagrangeResidue xs ys

theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -t := by omega
    have heq : t * t = (-t) * (-t) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg hneg hneg

theorem sumSqList_nonneg : ∀ (a : List Int), 0 ≤ sumSqList a
  | [] => Int.le_refl 0
  | x :: xs => by
      simp only [sumSqList]
      exact Int.add_nonneg (sq_nonneg x) (sumSqList_nonneg xs)

theorem crossSqList_nonneg (x y : Int) : ∀ (as bs : List Int), 0 ≤ crossSqList x y as bs
  | [], _ => Int.le_refl 0
  | _ :: _, [] => Int.le_refl 0
  | a :: as, b :: bs => by
      simp only [crossSqList]
      exact Int.add_nonneg (sq_nonneg (x * b - y * a)) (crossSqList_nonneg x y as bs)

theorem lagrangeResidue_nonneg : ∀ (a b : List Int), 0 ≤ lagrangeResidue a b
  | [], _ => Int.le_refl 0
  | _ :: _, [] => Int.le_refl 0
  | x :: xs, y :: ys => by
      simp only [lagrangeResidue]
      exact Int.add_nonneg (crossSqList_nonneg x y xs ys) (lagrangeResidue_nonneg xs ys)

/-- Helper ring identity for `crossSqList`:
`∑_i (x * b_i - y * a_i)^2 = x^2 * ∑ b_i^2 + y^2 * ∑ a_i^2 - 2 * x * y * ∑ a_i b_i`. -/
theorem crossSqList_expand (x y : Int) : ∀ (as bs : List Int), as.length = bs.length →
    crossSqList x y as bs =
      x * x * sumSqList bs + y * y * sumSqList as - 2 * (x * y) * dotList as bs
  | [], [], _ => by simp [crossSqList, sumSqList, dotList]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: as, b :: bs, h => by
      have hlen : as.length = bs.length := by simpa using h
      have ih := crossSqList_expand x y as bs hlen
      simp only [crossSqList, sumSqList, dotList]
      rw [ih]
      have hterm :
          (x * b - y * a) * (x * b - y * a) =
          x * x * (b * b) + y * y * (a * a) - 2 * (x * y) * (a * b) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have e1 : x * b * (x * b) = x * x * (b * b) := by
          rw [Int.mul_assoc x b (x * b), ← Int.mul_assoc b x b, Int.mul_comm b x,
              Int.mul_assoc x b b, ← Int.mul_assoc]
        have e2 : y * a * (y * a) = y * y * (a * a) := by
          rw [Int.mul_assoc y a (y * a), ← Int.mul_assoc a y a, Int.mul_comm a y,
              Int.mul_assoc y a a, ← Int.mul_assoc]
        have e3 : x * b * (y * a) = x * y * (a * b) := by
          rw [Int.mul_assoc x b (y * a), ← Int.mul_assoc b y a, Int.mul_comm b y,
              Int.mul_assoc y b a, Int.mul_comm b a, ← Int.mul_assoc]
        have e4 : y * a * (x * b) = x * y * (a * b) := by
          rw [Int.mul_comm (y * a) (x * b)]
          exact e3
        have e5 : 2 * (x * y) * (a * b) = 2 * (x * y * (a * b)) := Int.mul_assoc 2 (x * y) (a * b)
        rw [e1, e2, e3, e4, e5]
        omega
      rw [hterm, Int.mul_add, Int.mul_add, Int.mul_add]
      omega

/-- **Exact Lagrange identity** over `List Int`:
`(∑ a_i^2) * (∑ b_i^2) - (∑ a_i b_i)^2 = ∑_{i < j} (a_i b_j - a_j b_i)^2`. -/
theorem lagrange_identity : ∀ (a b : List Int), a.length = b.length →
    sumSqList a * sumSqList b - dotList a b * dotList a b = lagrangeResidue a b
  | [], [], _ => by simp [sumSqList, dotList, lagrangeResidue]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
      have hlen : xs.length = ys.length := by simpa using h
      have ih := lagrange_identity xs ys hlen
      have hcross := crossSqList_expand x y xs ys hlen
      simp only [sumSqList, dotList, lagrangeResidue]
      rw [hcross, ← ih]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
      have e1 : x * x * (y * y) = x * y * (x * y) :=
        calc x * x * (y * y) = x * (x * (y * y)) := Int.mul_assoc x x (y * y)
          _ = x * (y * (x * y)) := by
              rw [← Int.mul_assoc x y y, Int.mul_comm x y, Int.mul_assoc y x y, Int.mul_comm x y]
          _ = x * y * (x * y) := (Int.mul_assoc x y (x * y)).symm
      have e2 : sumSqList xs * (y * y) = y * y * sumSqList xs := Int.mul_comm _ _
      have e3 : dotList xs ys * (x * y) = x * y * dotList xs ys := Int.mul_comm _ _
      have e4 : 2 * (x * y) * dotList xs ys = 2 * (x * y * dotList xs ys) :=
        Int.mul_assoc 2 (x * y) (dotList xs ys)
      rw [e1, e2, e3, e4]
      omega

/-- **Exact discrete Cauchy–Schwarz inequality** over `List Int`. -/
theorem cauchy_schwarz_list (a b : List Int) (h : a.length = b.length) :
    dotList a b * dotList a b ≤ sumSqList a * sumSqList b := by
  have hL := lagrange_identity a b h
  have hR := lagrangeResidue_nonneg a b
  omega

theorem dotList_ones : ∀ (a : List Int), dotList a (List.replicate a.length (1 : Int)) = sumList a
  | [] => rfl
  | x :: xs => by
      simp only [List.length_cons, List.replicate_succ, dotList, sumList, Int.mul_one]
      rw [dotList_ones xs]

theorem sumSqList_ones : ∀ (n : Nat), sumSqList (List.replicate n (1 : Int)) = (n : Int)
  | 0 => rfl
  | n + 1 => by
      simp only [List.replicate_succ, sumSqList, Int.mul_one]
      rw [sumSqList_ones n]
      omega

/-- **Exact square-root cancellation / Cauchy–Schwarz bound**:
`(∑ a_i)^2 ≤ N * ∑ a_i^2` for any list `a` of length `N`. -/
theorem sq_sum_le_length_mul_sum_sq (a : List Int) :
    sumList a * sumList a ≤ (a.length : Int) * sumSqList a := by
  have hcs := cauchy_schwarz_list a (List.replicate a.length (1 : Int)) (by simp)
  rw [dotList_ones a, sumSqList_ones a.length, Int.mul_comm (sumSqList a) (a.length : Int)] at hcs
  exact hcs

/-!
## Part 4: Exact Character Orthogonality & Parseval on `Z / N Z`
-/

/-- Exact finite sum over `Fin n` in an arbitrary additive monoid `(R, zero, add)`. -/
def sumFinGen {R : Type} (zero : R) (add : R → R → R) : {n : Nat} → (Fin n → R) → R
  | 0, _ => zero
  | n + 1, f => add (sumFinGen zero add (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

/-- Minimal exact ring with a primitive `N`-th root of unity `ω` (no Mathlib required),
capturing character orthogonality and Parseval on `Z / N Z`. -/
structure CyclotomicRing (N : Nat) where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  ω : R
  order_pos : 0 < N
  pow : R → Nat → R := fun r k => Nat.rec one (fun _ acc => mul acc r) k
  pow_zero : ∀ r, pow r 0 = one
  pow_succ : ∀ r k, pow r (k + 1) = mul (pow r k) r
  ω_pow_N : pow ω N = one
  /-- Non-zero-divisor condition on `ω^k - 1` for `k % N ≠ 0`. -/
  prim_cancel : ∀ k x, k % N ≠ 0 → mul (add (pow ω k) (neg one)) x = zero → x = zero

namespace CyclotomicRing

variable {N : Nat} (C : CyclotomicRing N)

/-- Natural multiple `m • r` in `C.R`. -/
def nsmul (m : Nat) (r : C.R) : C.R :=
  match m with
  | 0 => C.zero
  | m + 1 => C.add (nsmul m r) r

/-- Character sum `∑_{x < m} r^x`. -/
def geomSum (r : C.R) : Nat → C.R
  | 0 => C.zero
  | m + 1 => C.add (geomSum r m) (C.pow r m)

theorem pow_add (r : C.R) (a : Nat) : ∀ b, C.pow r (a + b) = C.mul (C.pow r a) (C.pow r b)
  | 0 => by rw [Nat.add_zero, C.pow_zero, C.mul_one]
  | b + 1 => by
      rw [← Nat.add_assoc, C.pow_succ, C.pow_succ, pow_add r a b, C.mul_assoc]

theorem pow_mul (r : C.R) (a : Nat) : ∀ b, C.pow r (a * b) = C.pow (C.pow r a) b
  | 0 => by rw [Nat.mul_zero, C.pow_zero, C.pow_zero]
  | b + 1 => by
      rw [Nat.mul_succ, pow_add, C.pow_succ, pow_mul r a b]

theorem pow_one_eq_one : ∀ m, C.pow C.one m = C.one
  | 0 => C.pow_zero C.one
  | m + 1 => by rw [C.pow_succ, pow_one_eq_one m, C.one_mul]

theorem geomSum_one : ∀ m, geomSum C C.one m = nsmul C m C.one
  | 0 => rfl
  | m + 1 => by
      simp only [geomSum, nsmul]
      rw [geomSum_one m, pow_one_eq_one C m]

/-- Exact telescoping geometric-sum identity:
`(r - 1) * ∑_{x < m} r^x = r^m - 1`. -/
theorem geomSum_telescope (r : C.R) :
    ∀ m, C.mul (C.add r (C.neg C.one)) (geomSum C r m) = C.add (C.pow r m) (C.neg C.one)
  | 0 => by
      simp only [geomSum]
      rw [C.mul_zero, C.pow_zero, C.add_neg]
  | m + 1 => by
      simp only [geomSum]
      rw [C.mul_add, geomSum_telescope r m]
      rw [C.add_mul, C.mul_comm r (C.pow r m), ← C.pow_succ]
      have hneg1 : C.mul (C.neg C.one) (C.pow r m) = C.neg (C.pow r m) := by
        rw [C.mul_comm, C.mul_neg, C.mul_one]
      rw [hneg1]
      calc
        C.add (C.add (C.pow r m) (C.neg C.one)) (C.add (C.pow r (m + 1)) (C.neg (C.pow r m)))
            = C.add (C.add (C.pow r m) (C.neg (C.pow r m))) (C.add (C.pow r (m + 1)) (C.neg C.one)) := by
              rw [C.add_assoc, C.add_assoc, C.add_comm (C.neg C.one),
                  C.add_assoc, ← C.add_assoc (C.pow r (m + 1)),
                  C.add_comm (C.pow r (m + 1)) (C.neg (C.pow r m)),
                  C.add_assoc (C.neg (C.pow r m))]
        _ = C.add C.zero (C.add (C.pow r (m + 1)) (C.neg C.one)) := by rw [C.add_neg]
        _ = C.add (C.pow r (m + 1)) (C.neg C.one) := C.zero_add _

theorem ω_pow_mul_N (k : Nat) : C.pow (C.pow C.ω k) N = C.one := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, C.ω_pow_N, pow_one_eq_one]

theorem ω_pow_mod_zero (k : Nat) (hk : k % N = 0) : C.pow C.ω k = C.one := by
  have hdiv : k = N * (k / N) := by
    have := Nat.div_add_mod k N
    omega
  rw [hdiv, pow_mul, C.ω_pow_N, pow_one_eq_one]

/-- **Exact character orthogonality on `Z / N Z`**:
`∑_{x < N} (ω^k)^x = N • 1` if `k % N = 0`, and `0` otherwise. -/
theorem char_orthogonality (k : Nat) :
    geomSum C (C.pow C.ω k) N = if k % N = 0 then nsmul C N C.one else C.zero := by
  by_cases hk : k % N = 0
  · simp only [hk, ↓reduceIte]
    rw [ω_pow_mod_zero C k hk, geomSum_one C N]
  · simp only [hk, ↓reduceIte]
    apply C.prim_cancel k _ hk
    rw [geomSum_telescope, ω_pow_mul_N, C.add_neg]

end CyclotomicRing

/-- Concrete Gaussian integers `Z[i]` witnessing `CyclotomicRing 4` with `ω = i = (0, 1)`. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def imag : GaussInt := ⟨0, 1⟩
def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def mul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def normSq (a : GaussInt) : Int := a.re * a.re + a.im * a.im

def pow (r : GaussInt) : Nat → GaussInt
  | 0 => one
  | k + 1 => mul (pow r k) r

theorem ext {a b : GaussInt} (hr : a.re = b.re) (hi : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

/-- Concrete non-vacuous witness: `Z[i]` satisfies `CyclotomicRing 4` with `ω = i`. -/
def cyclotomic4 : CyclotomicRing 4 where
  R := GaussInt
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  add_assoc a b c := ext (by simp [add]; omega) (by simp [add]; omega)
  add_comm a b := ext (by simp [add]; omega) (by simp [add]; omega)
  zero_add a := ext (by simp [add, zero]) (by simp [add, zero])
  add_zero a := ext (by simp [add, zero]) (by simp [add, zero])
  add_neg a := ext (by simp [add, neg, zero]; omega) (by simp [add, neg, zero]; omega)
  mul_assoc a b c := ext
    (by
      simp only [mul]
      rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
      repeat rw [Int.mul_assoc]
      omega)
    (by
      simp only [mul]
      rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
      repeat rw [Int.mul_assoc]
      omega)
  mul_comm a b := ext
    (by simp only [mul]; rw [Int.mul_comm a.re b.re, Int.mul_comm a.im b.im])
    (by simp only [mul]; rw [Int.mul_comm a.re b.im, Int.mul_comm a.im b.re]; omega)
  one_mul a := ext (by simp [mul, one]) (by simp [mul, one])
  mul_one a := ext (by simp [mul, one]) (by simp [mul, one])
  zero_mul a := ext (by simp [mul, zero]) (by simp [mul, zero])
  mul_zero a := ext (by simp [mul, zero]) (by simp [mul, zero])
  mul_add a b c := ext
    (by simp only [mul, add]; rw [Int.mul_add, Int.mul_add]; omega)
    (by simp only [mul, add]; rw [Int.mul_add, Int.mul_add]; omega)
  add_mul a b c := ext
    (by simp only [mul, add]; rw [Int.add_mul, Int.add_mul]; omega)
    (by simp only [mul, add]; rw [Int.add_mul, Int.add_mul]; omega)
  mul_neg a b := ext
    (by simp only [mul, neg, Int.mul_neg]; omega)
    (by simp only [mul, neg, Int.mul_neg]; omega)
  ω := imag
  order_pos := by decide
  pow := pow
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ω_pow_N := rfl
  prim_cancel k x hk hmul := by
    have hpow : ∀ n, pow imag n =
        match n % 4 with
        | 0 => ⟨1, 0⟩
        | 1 => ⟨0, 1⟩
        | 2 => ⟨-1, 0⟩
        | _ => ⟨0, -1⟩ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [pow]
        rw [ih]
        have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hmod with h0 | h1 | h2 | h3
        · have hnext : (n + 1) % 4 = 1 := by omega
          simp [h0, hnext, mul, imag]
        · have hnext : (n + 1) % 4 = 2 := by omega
          simp [h1, hnext, mul, imag]
        · have hnext : (n + 1) % 4 = 3 := by omega
          simp [h2, hnext, mul, imag]
        · have hnext : (n + 1) % 4 = 0 := by omega
          simp [h3, hnext, mul, imag]
    rw [hpow k] at hmul
    have hcases : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · simp only [h1, add, neg, one, mul, zero] at hmul
      have hr := congrArg GaussInt.re hmul
      have hi := congrArg GaussInt.im hmul
      dsimp at hr hi
      exact ext (by change x.re = 0; omega) (by change x.im = 0; omega)
    · simp only [h2, add, neg, one, mul, zero] at hmul
      have hr := congrArg GaussInt.re hmul
      have hi := congrArg GaussInt.im hmul
      dsimp at hr hi
      exact ext (by change x.re = 0; omega) (by change x.im = 0; omega)
    · simp only [h3, add, neg, one, mul, zero] at hmul
      have hr := congrArg GaussInt.re hmul
      have hi := congrArg GaussInt.im hmul
      dsimp at hr hi
      exact ext (by change x.re = 0; omega) (by change x.im = 0; omega)

/-- Exact 4-point DFT on `Z / 4 Z` valued in `Z[i]`:
`f̂(k) = ∑_{x < 4} f(x) * i^{k * x}`. -/
def dft4 (f : Fin 4 → Int) (k : Fin 4) : GaussInt :=
  let c0 : GaussInt := ⟨f 0, 0⟩
  let c1 : GaussInt := mul ⟨f 1, 0⟩ (pow imag k.val)
  let c2 : GaussInt := mul ⟨f 2, 0⟩ (pow imag (2 * k.val))
  let c3 : GaussInt := mul ⟨f 3, 0⟩ (pow imag (3 * k.val))
  add (add c0 c1) (add c2 c3)

theorem dft4_eval0 (f : Fin 4 → Int) : dft4 f 0 = ⟨f 0 + f 1 + f 2 + f 3, 0⟩ := by
  apply ext <;> simp [dft4, pow, mul, add, one] <;> omega

theorem dft4_eval1 (f : Fin 4 → Int) : dft4 f 1 = ⟨f 0 - f 2, f 1 - f 3⟩ := by
  apply ext <;> simp [dft4, pow, mul, add, imag, one] <;> omega

theorem dft4_eval2 (f : Fin 4 → Int) : dft4 f 2 = ⟨f 0 - f 1 + f 2 - f 3, 0⟩ := by
  apply ext <;> simp [dft4, pow, mul, add, imag, one] <;> omega

theorem dft4_eval3 (f : Fin 4 → Int) : dft4 f 3 = ⟨f 0 - f 2, f 3 - f 1⟩ := by
  apply ext <;> simp [dft4, pow, mul, add, imag, one] <;> omega

/-- **Exact Parseval identity on `Z / 4 Z`** in `Z[i]`:
`∑_{k < 4} |f̂(k)|^2 = 4 * ∑_{x < 4} f(x)^2`. -/
theorem parseval_Z4 (f : Fin 4 → Int) :
    normSq (dft4 f 0) + normSq (dft4 f 1) + normSq (dft4 f 2) + normSq (dft4 f 3) =
      4 * (f 0 * f 0 + f 1 * f 1 + f 2 * f 2 + f 3 * f 3) := by
  rw [dft4_eval0, dft4_eval1, dft4_eval2, dft4_eval3]
  simp only [normSq, Int.mul_zero, Int.add_zero]
  have p1 (a b : Int) : (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm b a]
    omega
  have q1 := p1 (f 0 + f 2) (f 1 + f 3)
  have q2 := p1 (f 0) (f 2)
  have q3 := p1 (f 1) (f 3)
  have eA : f 0 + f 1 + f 2 + f 3 = (f 0 + f 2) + (f 1 + f 3) := by omega
  have eB : f 0 - f 1 + f 2 - f 3 = (f 0 + f 2) - (f 1 + f 3) := by omega
  have eC : (f 3 - f 1) * (f 3 - f 1) = (f 1 - f 3) * (f 1 - f 3) := by
    have hneg : f 3 - f 1 = -(f 1 - f 3) := by omega
    rw [hneg, Int.neg_mul_neg]
  rw [eA, eB, eC]
  omega

end GaussInt

/-!
## Part 5: Discrete Finite-Flow Weil Positivity & Prime-Code Congruence Stability
-/

/-- Finite sum over `Fin n` in `Int`. -/
def sumFinInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ +
      sumFinInt (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem sumFinInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [sumFinInt]
      rw [sumFinInt_add (n := n)]
      omega

theorem sumFinInt_const_mul : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    sumFinInt (fun i => c * f i) = c * sumFinInt f
  | 0, c, _ => by simp [sumFinInt]
  | n + 1, c, f => by
      simp only [sumFinInt]
      rw [sumFinInt_const_mul (n := n), Int.mul_add]

theorem sumFinInt_mul_const : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    sumFinInt (fun i => f i * c) = sumFinInt f * c
  | 0, _, c => by simp [sumFinInt]
  | n + 1, f, c => by
      simp only [sumFinInt]
      rw [sumFinInt_mul_const (n := n), Int.add_mul]

theorem sumFinInt_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → sumFinInt f = sumFinInt g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      simp only [sumFinInt]
      rw [h ⟨n, Nat.lt_succ_self n⟩]
      rw [sumFinInt_congr (n := n) (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

theorem sumFinInt_zero : ∀ {n : Nat}, sumFinInt (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by simp only [sumFinInt]; rw [sumFinInt_zero (n := n)]; rfl

theorem sumFinInt_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
      sumFinInt (fun j => sumFinInt (fun i => f i j))
  | 0, n, _ => by
      simp only [sumFinInt]
      exact (sumFinInt_zero (n := n)).symm
  | m + 1, n, f => by
      simp only [sumFinInt]
      rw [sumFinInt_comm (m := m) (n := n)]
      rw [← sumFinInt_add]

/-- Convert `Fin n → Int` to a `List Int` of length `n` preserving sums and square sums. -/
def finToList : {n : Nat} → (Fin n → Int) → List Int
  | 0, _ => []
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ ::
      finToList (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem finToList_length : ∀ {n : Nat} (f : Fin n → Int), (finToList f).length = n
  | 0, _ => rfl
  | n + 1, f => by simp [finToList, finToList_length]

theorem dotList_finToList : ∀ {n : Nat} (f g : Fin n → Int),
    dotList (finToList f) (finToList g) = sumFinInt (fun i => f i * g i)
  | 0, _, _ => rfl
  | n + 1, f, g => by
      simp only [finToList, dotList, sumFinInt]
      rw [dotList_finToList]

theorem sumSqList_finToList : ∀ {n : Nat} (f : Fin n → Int),
    sumSqList (finToList f) = sumFinInt (fun i => f i * f i)
  | 0, _ => rfl
  | n + 1, f => by
      simp only [finToList, sumSqList, sumFinInt]
      rw [sumSqList_finToList]

/-- Cyclic shift sum invariance on `Z / N Z` (`sumFinInt` of `x ↦ f ((x + g) % N)` equals `sumFinInt f`). -/
theorem sumFinInt_shift_one {N : Nat} (hN : 0 < N) (f : Fin N → Int) :
    sumFinInt (fun x : Fin N => f ⟨(x.val + 1) % N, Nat.mod_lt _ hN⟩) = sumFinInt f := by
  -- Prove by expressing partial sums up to k ≤ N:
  -- For k < N, ∑_{x < k} f(x+1) = ∑_{x < k+1} f(x) - f(0)
  have hpart : ∀ (k : Nat) (hk : k < N),
      sumFinInt (fun x : Fin k => f ⟨x.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt x.isLt) hk⟩) +
      f ⟨0, hN⟩ =
      sumFinInt (fun x : Fin (k + 1) => f ⟨x.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ x.isLt) hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [sumFinInt]
    | succ k ih =>
      intro hk
      have hk' : k < N := Nat.lt_of_succ_lt hk
      have hprev := ih hk'
      simp only [sumFinInt] at hprev ⊢
      omega
  cases N with
  | zero => exact False.elim (Nat.lt_irrefl 0 hN)
  | succ m =>
    have hm : m < m + 1 := Nat.lt_succ_self m
    have hsplit := hpart m hm
    simp only [sumFinInt]
    have hlast : (⟨(m + 1) % (m + 1), Nat.mod_lt _ hN⟩ : Fin (m + 1)) = ⟨0, hN⟩ := by
      apply Fin.ext
      exact Nat.mod_self (m + 1)
    rw [hlast]
    have hrest :
        sumFinInt (fun i : Fin m => f ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ hN⟩) =
        sumFinInt (fun i : Fin m => f ⟨i.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt i.isLt) hm⟩) := by
      apply sumFinInt_congr
      intro i
      congr 1
      apply Fin.ext
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
    rw [hrest]
    have hgoal :
        sumFinInt (fun x : Fin (m + 1) => f ⟨x.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ x.isLt) hm⟩) =
        f ⟨m, hm⟩ + sumFinInt (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      simp only [sumFinInt]
    rw [← hgoal]
    omega

theorem sumFinInt_shift {N : Nat} (hN : 0 < N) (f : Fin N → Int) :
    ∀ (s : Nat), sumFinInt (fun x : Fin N => f ⟨(x.val + s) % N, Nat.mod_lt _ hN⟩) = sumFinInt f
  | 0 => by
      apply sumFinInt_congr
      intro x
      congr 1
      apply Fin.ext
      simpa using Nat.mod_eq_of_lt x.isLt
  | s + 1 => by
      have hstep := sumFinInt_shift_one hN (fun y : Fin N => f ⟨(y.val + s) % N, Nat.mod_lt _ hN⟩)
      have hcongr :
          sumFinInt (fun x : Fin N => f ⟨(x.val + (s + 1)) % N, Nat.mod_lt _ hN⟩) =
          sumFinInt (fun x : Fin N => f ⟨((x.val + 1) % N + s) % N, Nat.mod_lt _ hN⟩) := by
        apply sumFinInt_congr
        intro x
        congr 1
        apply Fin.ext
        dsimp only
        have h1 : (x.val + (s + 1)) % N = ((x.val + 1) + s) % N := by
          congr 1; omega
        rw [h1, Nat.add_mod, ← Nat.mod_mod (x.val + 1) N, ← Nat.add_mod, Nat.mod_mod]
      rw [hcongr, hstep, sumFinInt_shift hN f s]

/-- Discrete cyclic Weil quadratic correlation on `Z / N Z`:
`weilQuad ψ g = ∑_{x ∈ Z/NZ} ψ(x) * ψ(x + g)`. -/
def weilQuad (N : Nat) (hN : 0 < N) (ψ : Fin N → Int) (g : Fin N) : Int :=
  sumFinInt (fun x : Fin N => ψ x * ψ ⟨(x.val + g.val) % N, Nat.mod_lt _ hN⟩)

/-- At `g = 0`, `weilQuad ψ 0 = ∑_x ψ(x)^2`. -/
theorem weilQuad_zero (N : Nat) (hN : 0 < N) (ψ : Fin N → Int) :
    weilQuad N hN ψ ⟨0, hN⟩ = sumFinInt (fun x : Fin N => ψ x * ψ x) := by
  unfold weilQuad
  apply sumFinInt_congr
  intro x
  have h0 : (⟨(x.val + 0) % N, Nat.mod_lt _ hN⟩ : Fin N) = x := by
    apply Fin.ext
    simpa using Nat.mod_eq_of_lt x.isLt
  rw [h0]

/-- **Discrete finite-flow Weil total-sum positivity**:
`∑_{g ∈ Z/NZ} weilQuad ψ g = (∑_x ψ(x))^2 ≥ 0`. -/
theorem weilQuad_sum_eq_sq (N : Nat) (hN : 0 < N) (ψ : Fin N → Int) :
    sumFinInt (fun g : Fin N => weilQuad N hN ψ g) = sumFinInt ψ * sumFinInt ψ := by
  unfold weilQuad
  rw [sumFinInt_comm]
  have hinner : ∀ x : Fin N,
      sumFinInt (fun g : Fin N => ψ x * ψ ⟨(x.val + g.val) % N, Nat.mod_lt _ hN⟩) =
      ψ x * sumFinInt ψ := by
    intro x
    rw [sumFinInt_const_mul]
    congr 1
    have hcomm :
        sumFinInt (fun g : Fin N => ψ ⟨(x.val + g.val) % N, Nat.mod_lt _ hN⟩) =
        sumFinInt (fun g : Fin N => ψ ⟨(g.val + x.val) % N, Nat.mod_lt _ hN⟩) := by
      apply sumFinInt_congr
      intro g
      congr 1
      apply Fin.ext
      rw [Nat.add_comm]
    rw [hcomm, sumFinInt_shift hN ψ x.val]
  rw [sumFinInt_congr hinner, sumFinInt_mul_const]

theorem weilQuad_sum_nonneg (N : Nat) (hN : 0 < N) (ψ : Fin N → Int) :
    0 ≤ sumFinInt (fun g : Fin N => weilQuad N hN ψ g) := by
  rw [weilQuad_sum_eq_sq N hN ψ]
  exact sq_nonneg (sumFinInt ψ)

/-- **Discrete Weil Cauchy–Schwarz / correlation bound**:
for every shift `g ∈ Z / N Z`, `(weilQuad ψ g)^2 ≤ (weilQuad ψ 0)^2`. -/
theorem weilQuad_cauchy_schwarz_bound (N : Nat) (hN : 0 < N) (ψ : Fin N → Int) (g : Fin N) :
    weilQuad N hN ψ g * weilQuad N hN ψ g ≤
      weilQuad N hN ψ ⟨0, hN⟩ * weilQuad N hN ψ ⟨0, hN⟩ := by
  let ψShift : Fin N → Int := fun x => ψ ⟨(x.val + g.val) % N, Nat.mod_lt _ hN⟩
  have hlen : (finToList ψ).length = (finToList ψShift).length := by
    rw [finToList_length, finToList_length]
  have hcs := cauchy_schwarz_list (finToList ψ) (finToList ψShift) hlen
  rw [dotList_finToList, sumSqList_finToList, sumSqList_finToList] at hcs
  have hsq : sumFinInt (fun x : Fin N => ψShift x * ψShift x) =
      sumFinInt (fun x : Fin N => ψ x * ψ x) :=
    sumFinInt_shift hN (fun x => ψ x * ψ x) g.val
  rw [hsq] at hcs
  rw [weilQuad_zero N hN ψ]
  exact hcs

/-- Discrete flow shift iteration `z + j • p`. -/
def iterShift {Z : Type} (add : Z → Z → Z) (z p : Z) : Nat → Z
  | 0 => z
  | j + 1 => add (iterShift add z p j) p

/-- **Discrete prime-code congruence stability** (`Code.Lipschitz` multi-step drift bound):
if a discrete code `A : Z → State` has single prime-step distance `≤ stepBound`
in a metric satisfying `dist_refl` and `dist_tri`, then `j` prime steps deviate by `≤ j * stepBound`. -/
theorem prime_code_congruence_iter
    {Z State : Type} (add : Z → Z → Z) (A : Z → State) (dist : State → State → Int)
    (dist_refl : ∀ u, dist u u = 0)
    (dist_tri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    (p : Z) (stepBound : Int)
    (hStep : ∀ z, dist (A (add z p)) (A z) ≤ stepBound)
    (z : Z) :
    ∀ j : Nat, dist (A (iterShift add z p j)) (A z) ≤ (j : Int) * stepBound
  | 0 => by
      simp only [iterShift, dist_refl, Int.natCast_zero, Int.zero_mul]
      exact Int.le_refl 0
  | j + 1 => by
      have ih := prime_code_congruence_iter add A dist dist_refl dist_tri p stepBound hStep z j
      have h1 := hStep (iterShift add z p j)
      have ht := dist_tri (A (add (iterShift add z p j) p)) (A (iterShift add z p j)) (A z)
      have hj : ((j + 1 : Nat) : Int) * stepBound = (j : Int) * stepBound + stepBound := by
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      simp only [iterShift]
      rw [hj]
      omega

/-- Multi-prime congruence stability along any finite list of shifts `[p_1, ..., p_k]`. -/
def applyShifts {Z : Type} (add : Z → Z → Z) (z : Z) : List Z → Z
  | [] => z
  | p :: ps => applyShifts add (add z p) ps

theorem prime_code_multi_shift_bound
    {Z State : Type} (add : Z → Z → Z) (A : Z → State) (dist : State → State → Int)
    (dist_refl : ∀ u, dist u u = 0)
    (dist_tri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    (stepBound : Int)
    (hStep : ∀ z p, dist (A (add z p)) (A z) ≤ stepBound) :
    ∀ (ps : List Z) (z : Z),
      dist (A (applyShifts add z ps)) (A z) ≤ (ps.length : Int) * stepBound
  | [], z => by
      simp only [applyShifts, dist_refl, List.length_nil, Int.natCast_zero, Int.zero_mul]
      exact Int.le_refl 0
  | p :: ps, z => by
      have ih := prime_code_multi_shift_bound add A dist dist_refl dist_tri stepBound hStep ps (add z p)
      have h1 := hStep z p
      have ht := dist_tri (A (applyShifts add (add z p) ps)) (A (add z p)) (A z)
      simp only [applyShifts, List.length_cons]
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega

#print axioms gln_codes_route_implies_critical_line
#print axioms gln_interface_equiv_conj
#print axioms rhd03_to_gln_route_bridge
#print axioms toy_lipschitz_not_faithful
#print axioms toy_faithful_not_lipschitz
#print axioms critical_line_symmetry_collapse_int
#print axioms critical_line_symmetry_collapse_rat
#print axioms isXi_re_eq_exact
#print axioms lagrange_identity
#print axioms cauchy_schwarz_list
#print axioms sq_sum_le_length_mul_sum_sq
#print axioms CyclotomicRing.char_orthogonality
#print axioms GaussInt.parseval_Z4
#print axioms weilQuad_sum_eq_sq
#print axioms weilQuad_sum_nonneg
#print axioms weilQuad_cauchy_schwarz_bound
#print axioms prime_code_congruence_iter
#print axioms prime_code_multi_shift_bound

end MathCan.GLNCodesWeilBridge
