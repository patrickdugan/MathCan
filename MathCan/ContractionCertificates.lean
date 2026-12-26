import Std
import Lean

namespace MathCan.ContractionCertificates

/-- Integer-scaled residual certificate: q > p represents gamma = p/q.
    The distance and residual are nonnegative integer upper bounds.
    Multiplication is kept explicit to avoid division and rounding. -/
theorem residualScaled (q p d r : Int)
    (h : q * d ≤ q * r + p * d) :
    (q - p) * d ≤ q * r := by
  rw [Int.sub_mul]
  omega

/-- A residual budget yields an error certificate in scaled units. -/
theorem stoppingScaled (q p d r budget : Int)
    (h : q * d ≤ q * r + p * d)
    (hb : q * r ≤ (q - p) * budget) :
    (q - p) * d ≤ (q - p) * budget :=
  Int.le_trans (residualScaled q p d r h) hb

/-- Exact zero-defect intertwining sends fixed points to fixed points. -/
theorem quotientFixed {A B : Type} (T : A → A) (U : B → B)
    (Q : A → B) (x : A)
    (commutes : ∀ a, Q (T a) = U (Q a))
    (fixed : T x = x) : U (Q x) = Q x := by
  rw [← commutes x, fixed]

/-- A unique quotient fixed point identifies the compressed solution. -/
theorem quotientUnique {A B : Type} (T : A → A) (U : B → B)
    (Q : A → B) (x : A) (y : B)
    (commutes : ∀ a, Q (T a) = U (Q a))
    (fixed : T x = x)
    (unique : ∀ z, U z = z → z = y) :
    Q x = y :=
  unique (Q x) (quotientFixed T U Q x commutes fixed)

/-- Defect plus contraction error gives a scaled quotient bound. -/
theorem approximateQuotientScaled (q p d defect : Int)
    (h : q * d ≤ q * defect + p * d) :
    (q - p) * d ≤ q * defect :=
  residualScaled q p d defect h

/-- Two error sources can be budgeted separately. -/
theorem combinedBudgetScaled (q p d residual defect budget : Int)
    (h : q * d ≤ q * (residual + defect) + p * d)
    (hb : q * (residual + defect) ≤ (q - p) * budget) :
    (q - p) * d ≤ (q - p) * budget :=
  stoppingScaled q p d (residual + defect) budget h hb

/-- The scaled bound can be attained exactly for every integer parameter pair. -/
theorem sharpScaled (q p k : Int) :
    (q - p) * (q * k) = q * ((q - p) * k) := by
  rw [← Int.mul_assoc, Int.mul_comm (q - p) q, Int.mul_assoc]

/-- Fixed-point observations alone need not identify a concrete state. -/
theorem collapsedObservationCounterexample :
    ∃ (Q : Bool → Unit) (T : Bool → Bool) (U : Unit → Unit),
      (∀ x, Q (T x) = U (Q x)) ∧
      T true = true ∧ T false = false ∧
      Q true = Q false ∧ true ≠ false := by
  exact ⟨fun _ => (), id, id, fun _ => rfl, rfl, rfl, rfl, by decide⟩

/-- A finite Boolean state space, represented recursively. -/
def BooleanState : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × BooleanState n

/-- Number of leaves in an explicit enumeration of Boolean states. -/
def explicitLeaves : Nat → Nat
  | 0 => 1
  | n + 1 => explicitLeaves n + explicitLeaves n

theorem explicitLeavesPow (n : Nat) : explicitLeaves n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [explicitLeaves, ih, Nat.pow_succ, Nat.mul_two]

/-- A decoder that recovers every concrete state forces injectivity. -/
theorem losslessEncodingInjective {A B : Type}
    (encode : A → B) (decode : B → A)
    (roundtrip : ∀ a, decode (encode a) = a)
    (a b : A) (collision : encode a = encode b) : a = b := by
  calc
    a = decode (encode a) := (roundtrip a).symm
    _ = decode (encode b) := congrArg decode collision
    _ = b := roundtrip b

/-- Exact quotient dynamics and a lossless decoder recover the concrete
    fixed point whenever the quotient fixed point is unique. -/
theorem decodedQuotientFixed {A B : Type}
    (T : A → A) (U : B → B) (Q : A → B) (D : B → A)
    (x : A) (y : B)
    (commutes : ∀ a, Q (T a) = U (Q a))
    (fixed : T x = x)
    (unique : ∀ z, U z = z → z = y)
    (roundtrip : D (Q x) = x) : D y = x := by
  rw [← quotientUnique T U Q x y commutes fixed unique]
  exact roundtrip

/-- A decoder exists on the image of the solution set when a given
    decoder is correct on that set. This yields solution-relative injectivity. -/
theorem solutionRelativeInjective {A B : Type}
    (S : A → Prop) (Q : A → B) (D : B → A)
    (correct : ∀ a, S a → D (Q a) = a)
    (a b : A) (ha : S a) (hb : S b)
    (collision : Q a = Q b) : a = b := by
  calc
    a = D (Q a) := (correct a ha).symm
    _ = D (Q b) := congrArg D collision
    _ = b := correct b hb

/-- Solution validity can descend to the quotient even when state
    identity is lost, provided validity is constant on each fiber. -/
theorem validityTransport {A B : Type}
    (S : A → Prop) (Q : A → B)
    (fiber : ∀ a b, Q a = Q b → (S a ↔ S b))
    (a b : A) (h : Q a = Q b) (ha : S a) : S b :=
  (fiber a b h).mp ha

/-- A sufficient certificate for lifting a quotient solution. -/
theorem certifiedLift {A B : Type}
    (S : A → Prop) (V : B → Prop) (Q : A → B) (D : B → A)
    (sound : ∀ a, V (Q a) → S a)
    (y : B) (hy : V y) (roundtrip : Q (D y) = y) : S (D y) := by
  apply sound
  rw [roundtrip]
  exact hy

/-- The discrete-time metric argument, separated from any particular metric
    library: scaled triangle and contraction premises imply a residual bound. -/
theorem metricResidualScaled (q p d r step : Int)
    (triangle : q * d ≤ q * r + step)
    (contract : step ≤ p * d) :
    (q - p) * d ≤ q * r := by
  apply residualScaled
  omega

/-- A quotient verifier is complete on concrete solutions and sound on
    decoded accepted states. A concrete solution supplies an accepted code. -/
theorem certificateRelativeRecovery {A B : Type}
    (S : A → Prop) (V : B → Prop) (Q : A → B) (D : B → A)
    (complete : ∀ a, S a → V (Q a))
    (sound : ∀ b, V b → S (D b))
    (a : A) (ha : S a) : S (D (Q a)) :=
  sound (Q a) (complete a ha)

/-- Validity factors through Q exactly when it is constant on its fibers.
    The constructed verifier uses existential quantification; this theorem
    makes no claim about its computational cost. -/
theorem validityFactors {A B : Type} (S : A → Prop) (Q : A → B)
    (fiber : ∀ a b, Q a = Q b → (S a ↔ S b)) :
    ∃ V : B → Prop, ∀ a, V (Q a) ↔ S a := by
  refine ⟨fun y => ∃ b, Q b = y ∧ S b, ?_⟩
  intro a
  constructor
  · rintro ⟨b, h, hb⟩
    exact (fiber b a h).mp hb
  · intro ha
    exact ⟨a, rfl, ha⟩

/-- Conversely, a quotient verifier agreeing with concrete validity
    rules out collisions between valid and invalid states. -/
theorem factorImpliesFiber {A B : Type} (S : A → Prop) (Q : A → B)
    (V : B → Prop) (agree : ∀ a, V (Q a) ↔ S a)
    (a b : A) (h : Q a = Q b) : S a ↔ S b := by
  calc
    S a ↔ V (Q a) := (agree a).symm
    _ ↔ V (Q b) := by rw [h]
    _ ↔ S b := agree b

/-- A constant quotient can preserve existence and recover a valid
    representative while losing the identity of individual solutions.
    The decoder in this example is supplied as part of the certificate. -/
theorem representativeNotIdentity :
    ∃ (Q : Bool → Unit) (D : Unit → Bool) (S : Bool → Prop),
      S true ∧ S false ∧
      (∀ a, S a → S (D (Q a))) ∧
      Q true = Q false ∧ D (Q false) ≠ false := by
  exact ⟨fun _ => (), fun _ => true, fun _ => True,
    True.intro, True.intro, fun _ _ => True.intro, rfl, by decide⟩

/-- Explicit accounting for all stages of a compactified solver. -/
structure CompactificationCost where
  encode : Nat
  solve : Nat
  decode : Nat
  verify : Nat

def CompactificationCost.total (c : CompactificationCost) : Nat :=
  c.encode + c.solve + c.decode + c.verify

/-- No individual stage can exceed the total certified cost. -/
theorem decodeCostBound (c : CompactificationCost) :
    c.decode ≤ c.total := by
  unfold CompactificationCost.total
  omega

/-- A smaller quotient solve cost alone does not establish acceleration. -/
theorem cheaperSolveCounterexample :
    ∃ c : CompactificationCost, c.solve < 10 ∧ 10 < c.total := by
  exact ⟨⟨1, 1, 10, 1⟩, by decide, by decide⟩

/-- Setup costs amortize across repeated queries only when the per-query
    savings pay for the setup. -/
theorem amortizedAdvantage (setup n oldCost newCost : Nat)
    (h : setup + n * newCost < n * oldCost) :
    n * newCost < n * oldCost := by
  omega

/-- Separate certified upper bounds imply an end-to-end budget. -/
theorem totalBudget (c : CompactificationCost) (e s d v : Nat)
    (he : c.encode ≤ e) (hs : c.solve ≤ s)
    (hd : c.decode ≤ d) (hv : c.verify ≤ v) :
    c.total ≤ e + s + d + v := by
  unfold CompactificationCost.total
  omega

/-- If the ordinary cost is expressed as the new cost plus a saving,
    strict amortized advantage is exactly setup < accumulated savings. -/
theorem breakEvenSavings (setup n newCost saving : Nat) :
    setup + n * newCost < n * (newCost + saving) ↔
    setup < n * saving := by
  rw [Nat.mul_add]
  omega

/-- At zero per-query savings there is no strict amortized advantage. -/
theorem noSavingsNoAdvantage (setup n cost : Nat) :
    ¬ (setup + n * cost < n * cost) := by
  omega

/-- The savings criterion remains true when additional queries are served. -/
theorem savingsMonotone (setup n extra saving : Nat)
    (h : setup < n * saving) :
    setup < (n + extra) * saving := by
  rw [Nat.add_mul]
  omega

/-- Conservative cost certificates justify an actual strict advantage. -/
theorem certifiedAdvantage (actual upper baseline : Nat)
    (h : actual ≤ upper) (h' : upper < baseline) :
    actual < baseline := by
  omega

/-- Costs are nonnegative; savings may be negative on a cache miss. -/
structure QueryCost where
  ordinary : Nat
  compact : Nat

def ordinaryTotal : List QueryCost → Int
  | [] => 0
  | x :: xs => (x.ordinary : Int) + ordinaryTotal xs

def compactTotal : List QueryCost → Int
  | [] => 0
  | x :: xs => (x.compact : Int) + compactTotal xs

def netSavings : List QueryCost → Int
  | [] => 0
  | x :: xs => (x.ordinary : Int) - (x.compact : Int) + netSavings xs

theorem netSavings_eq (xs : List QueryCost) :
    netSavings xs = ordinaryTotal xs - compactTotal xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [netSavings, ordinaryTotal, compactTotal, ih]
    omega

/-- Exact heterogeneous break-even condition, including negative savings. -/
theorem heterogeneousBreakEven (setup : Nat) (xs : List QueryCost) :
    (setup : Int) + compactTotal xs < ordinaryTotal xs ↔
    (setup : Int) < netSavings xs := by
  rw [netSavings_eq]
  omega

theorem netSavingsAppend (xs ys : List QueryCost) :
    netSavings (xs ++ ys) = netSavings xs + netSavings ys := by
  induction xs with
  | nil => simp [netSavings]
  | cons x xs ih =>
    simp only [List.cons_append, netSavings, ih]
    omega

/-- A previously profitable cache remains profitable if future work
    contributes nonnegative net savings. -/
theorem extensionPreservesAdvantage (setup : Nat) (xs ys : List QueryCost)
    (profitable : (setup : Int) < netSavings xs)
    (nonnegative : 0 ≤ netSavings ys) :
    (setup : Int) < netSavings (xs ++ ys) := by
  rw [netSavingsAppend]
  omega

/-- Setup and retention costs both need to be paid by the signed savings. -/
theorem cacheAdmission (setup retention : Nat) (xs : List QueryCost) :
    (setup : Int) + (retention : Int) + compactTotal xs < ordinaryTotal xs ↔
    (setup : Int) + (retention : Int) < netSavings xs := by
  rw [netSavings_eq]
  omega

/-- A cache hit can pay the setup cost and a later miss can erase that gain. -/
theorem heterogeneousNonmonotone :
    ∃ xs ys : List QueryCost,
      1 < netSavings xs ∧ netSavings (xs ++ ys) ≤ 1 := by
  exact ⟨[⟨5, 2⟩], [⟨1, 5⟩], by decide, by decide⟩

/-- A workload with positive final savings may require working capital. -/
theorem positiveFinalNegativePrefix :
    ∃ xs ys : List QueryCost,
      0 < netSavings (xs ++ ys) ∧ netSavings xs < 0 := by
  exact ⟨[⟨1, 4⟩], [⟨6, 1⟩], by decide, by decide⟩

/-- Solvency requires the cumulative signed savings to stay within
    the available reserve at every prefix, including the full workload. -/
def PrefixSolvent (reserve : Int) (xs : List QueryCost) : Prop :=
  ∀ pre suf : List QueryCost, xs = pre ++ suf →
    0 ≤ reserve + netSavings pre

theorem prefixSolventFinal (reserve : Int) (xs : List QueryCost)
    (h : PrefixSolvent reserve xs) :
    0 ≤ reserve + netSavings xs :=
  h xs [] (by simp)

/-- Signed savings of an individual query. -/
def querySaving (x : QueryCost) : Int :=
  (x.ordinary : Int) - (x.compact : Int)

/-- Solvency decomposes into the empty prefix and the remaining workload. -/
theorem prefixSolventCons (r : Int) (x : QueryCost) (xs : List QueryCost) :
    PrefixSolvent r (x :: xs) ↔
      0 ≤ r ∧ PrefixSolvent (r + querySaving x) xs := by
  constructor
  · intro h
    constructor
    · have h0 := h [] (x :: xs) rfl
      simpa [netSavings] using h0
    · intro pre suf hs
      have hfull : x :: xs = (x :: pre) ++ suf :=
        congrArg (List.cons x) hs
      have hp := h (x :: pre) suf hfull
      simp only [netSavings] at hp
      unfold querySaving
      omega
  · rintro ⟨h0, ht⟩ pre suf hs
    cases pre with
    | nil => simpa [netSavings] using h0
    | cons y pre =>
      change x :: xs = y :: (pre ++ suf) at hs
      have he := (List.cons.inj hs).1
      have htail := (List.cons.inj hs).2
      subst y
      have hp := ht pre suf htail
      simp only [netSavings]
      unfold querySaving at hp
      omega

theorem prefixSolventNil (r : Int) :
    PrefixSolvent r [] ↔ 0 ≤ r := by
  constructor
  · intro h
    have h0 := h [] [] rfl
    simpa [netSavings] using h0
  · intro hr pre suf hs
    cases pre with
    | nil => simpa [netSavings] using hr
    | cons x pre => simp at hs

/-- Minimum initial compute reserve, including the empty prefix. -/
def minimumReserve : List QueryCost → Int
  | [] => 0
  | x :: xs =>
    let need := minimumReserve xs - querySaving x
    if 0 ≤ need then need else 0

/-- The backward recurrence is both necessary and sufficient. -/
theorem prefixSolventIffMinimum (r : Int) (xs : List QueryCost) :
    PrefixSolvent r xs ↔ minimumReserve xs ≤ r := by
  induction xs generalizing r with
  | nil =>
    simpa only [minimumReserve] using prefixSolventNil r
  | cons x xs ih =>
    rw [prefixSolventCons, ih]
    simp only [minimumReserve]
    split <;> omega

theorem minimumReserveSufficient (xs : List QueryCost) :
    PrefixSolvent (minimumReserve xs) xs :=
  (prefixSolventIffMinimum _ xs).2 (Int.le_refl _)

theorem minimumReserveNecessary (r : Int) (xs : List QueryCost)
    (h : PrefixSolvent r xs) : minimumReserve xs ≤ r :=
  (prefixSolventIffMinimum r xs).1 h

theorem minimumReserveNonnegative (xs : List QueryCost) :
    0 ≤ minimumReserve xs := by
  have h := minimumReserveSufficient xs [] xs rfl
  simpa [netSavings] using h

/-- The terminal balance alone can understate the required reserve. -/
theorem minimumReserveWorkingCapitalWitness :
    minimumReserve [⟨1, 4⟩, ⟨6, 1⟩] = 3 ∧
      netSavings [⟨1, 4⟩, ⟨6, 1⟩] = 2 := by
  decide

end MathCan.ContractionCertificates
