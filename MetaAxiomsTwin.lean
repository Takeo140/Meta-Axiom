/-
  Meta-Axioms — Digital Twin Version (`MetaAxiomsTwin`)

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
  Pairs a physical system (`PhysicalSnapshot`) with a synchronized virtual
  twin (`DigitalTwin`) over finite sites `Fin n`, exact integers `Int`,
  `Bool`, and 4-bit status masks `BitVec 4`.

  Key guarantees:
    1. Exact telemetry resynchronization (`syncFromPhysical_zero_error`)
    2. Near-optimality transfer from twin minimizer to physical system
       (`twin_min_near_optimal_phys`: `phys.L x₀ ≤ phys.L x + 2 * ε`)
    3. Safety-margin transfer (`twin_safety_transfer`)
    4. Convex macro error bound preservation (`weightedSum_sync_bound`)
    5. Non-destructive shadow "what-if" simulation (`simulateWhatIf_preserves_phys`)
-/

namespace MetaAxiomsTwin

/-! ## Core Primitives & Status Bitmasks -/

def absInt (z : Int) : Int :=
  if 0 ≤ z then z else -z

def allSites {n : Nat} (pred : Fin n → Bool) : Bool :=
  (List.finRange n).all pred

abbrev TwinStatusMask := BitVec 4

def bitSynced     : TwinStatusMask := 0b0001#4  -- ∀ x, |phys.L x - twin.L x| ≤ ε
def bitMinValid   : TwinStatusMask := 0b0010#4  -- A1: twin.x₀ minimizes twin.L
def bitContinuous : TwinStatusMask := 0b0100#4  -- A2: twin.L is K-Lipschitz on graph
def bitConsistent : TwinStatusMask := 0b1000#4  -- A3: C(twin.L) = true ∧ C(counter) = false
def healthyTwinMask : TwinStatusMask := bitSynced ||| bitMinValid ||| bitContinuous ||| bitConsistent

/-! ## Discrete A1–A4 Definitions -/

def IsMinimalD {n : Nat} (L : Fin n → Int) (x₀ : Fin n) : Prop :=
  ∀ x : Fin n, L x₀ ≤ L x

def isMinimalBool {n : Nat} (L : Fin n → Int) (x₀ : Fin n) : Bool :=
  allSites (fun x => decide (L x₀ ≤ L x))

def IsDiscreteContinuous {n : Nat} (adj : Fin n → Fin n → Bool) (K : Int)
    (L : Fin n → Int) : Prop :=
  ∀ x y : Fin n, adj x y = true → absInt (L x - L y) ≤ K

def isDiscreteContinuousBool {n : Nat} (adj : Fin n → Fin n → Bool) (K : Int)
    (L : Fin n → Int) : Bool :=
  allSites fun x =>
    allSites fun y =>
      !adj x y || decide (absInt (L x - L y) ≤ K)

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def weightedSum {n : Nat} (pairs : List (Int × (Fin n → Int))) (x : Fin n) : Int :=
  match pairs with
  | [] => 0
  | (w, f) :: rest => w * f x + weightedSum rest x

/-! ## Physical Snapshot & Virtual Digital Twin -/

/-- Telemetry snapshot captured from the physical system at discrete tick `tick`. -/
structure PhysicalSnapshot (n : Nat) where
  tick : Nat
  L    : Fin n → Int

/-- Virtual twin model paired with the physical snapshot. -/
structure DigitalTwin (n : Nat) where
  phys      : PhysicalSnapshot n
  twinTick  : Nat
  L         : Fin n → Int
  x₀        : Fin n
  adj       : Fin n → Fin n → Bool
  K         : Int
  tol       : Int          -- allowed synchronization tolerance ε ≥ 0
  C         : (Fin n → Int) → Bool
  hTol      : 0 ≤ tol

/-- Pointwise synchronization error `|phys.L x - twin.L x|`. -/
def syncError {n : Nat} (dt : DigitalTwin n) (x : Fin n) : Int :=
  absInt (dt.phys.L x - dt.L x)

/-- Twin is synchronized with the physical system within tolerance `ε = dt.tol`. -/
def IsSynced {n : Nat} (dt : DigitalTwin n) : Prop :=
  ∀ x : Fin n, syncError dt x ≤ dt.tol

def isSyncedBool {n : Nat} (dt : DigitalTwin n) : Bool :=
  allSites (fun x => decide (syncError dt x ≤ dt.tol))

/-- Drift alarm: true when at least one site exceeds tolerance `ε`. -/
def hasDrift {n : Nat} (dt : DigitalTwin n) : Bool :=
  !isSyncedBool dt

/-- Resynchronize the virtual twin from the latest physical telemetry snapshot. -/
def syncFromPhysical {n : Nat} (dt : DigitalTwin n) (newX₀ : Fin n) : DigitalTwin n :=
  { dt with
    twinTick := dt.phys.tick
    L        := dt.phys.L
    x₀       := newX₀ }

/-- Non-destructive shadow "what-if" simulation: updates only the twin's field `L`,
    leaving `phys` untouched. -/
def simulateWhatIf {n : Nat} (dt : DigitalTwin n) (candL : Fin n → Int)
    (candX₀ : Fin n) : DigitalTwin n :=
  { dt with L := candL, x₀ := candX₀ }

/-- Compute the 4-bit health/compliance status mask for the digital twin. -/
def evaluateTwinStatus {n : Nat} (dt : DigitalTwin n)
    (counterexample : Fin n → Int) : TwinStatusMask :=
  let s := isSyncedBool dt
  let a1 := isMinimalBool dt.L dt.x₀
  let a2 := isDiscreteContinuousBool dt.adj dt.K dt.L
  let a3 := dt.C dt.L && !dt.C counterexample
  (if s  then bitSynced     else 0#4) |||
  (if a1 then bitMinValid   else 0#4) |||
  (if a2 then bitContinuous else 0#4) |||
  (if a3 then bitConsistent else 0#4)

/-! ## Core Digital Twin Theorems (Lean 4 Core Only, Zero `sorry`) -/

lemma absInt_self_zero (z : Int) : absInt (z - z) = 0 := by
  simp [absInt]

lemma absInt_bounds (z : Int) : -absInt z ≤ z ∧ z ≤ absInt z := by
  unfold absInt
  split <;> omega

lemma absInt_add_le (a b : Int) : absInt (a + b) ≤ absInt a + absInt b := by
  unfold absInt
  split <;> split <;> split <;> omega

/-- Resynchronization eliminates all synchronization error at every site. -/
theorem syncFromPhysical_zero_error {n : Nat} (dt : DigitalTwin n)
    (newX₀ : Fin n) (x : Fin n) :
    syncError (syncFromPhysical dt newX₀) x = 0 := by
  simp [syncError, syncFromPhysical, absInt_self_zero]

/-- After resynchronization, the twin is guaranteed to satisfy `IsSynced`. -/
theorem syncFromPhysical_is_synced {n : Nat} (dt : DigitalTwin n)
    (newX₀ : Fin n) :
    IsSynced (syncFromPhysical dt newX₀) := by
  intro x
  rw [syncFromPhysical_zero_error]
  exact dt.hTol

/-- A shadow "what-if" simulation never modifies the physical snapshot. -/
theorem simulateWhatIf_preserves_phys {n : Nat} (dt : DigitalTwin n)
    (candL : Fin n → Int) (candX₀ : Fin n) :
    (simulateWhatIf dt candL candX₀).phys = dt.phys := rfl

/-- Near-optimality transfer:
    if the twin is synced within `ε = dt.tol` and `dt.x₀` minimizes `dt.L`,
    then `dt.x₀` is within `2 * ε` of optimal on the *physical* system. -/
theorem twin_min_near_optimal_phys {n : Nat} (dt : DigitalTwin n)
    (hsync : IsSynced dt) (hmin : IsMinimalD dt.L dt.x₀) (x : Fin n) :
    dt.phys.L dt.x₀ ≤ dt.phys.L x + 2 * dt.tol := by
  have e0 := absInt_bounds (dt.phys.L dt.x₀ - dt.L dt.x₀)
  have ex := absInt_bounds (dt.phys.L x - dt.L x)
  have s0 : syncError dt dt.x₀ ≤ dt.tol := hsync dt.x₀
  have sx : syncError dt x ≤ dt.tol := hsync x
  have hm : dt.L dt.x₀ ≤ dt.L x := hmin x
  unfold syncError at s0 sx
  omega

/-- Safety-margin transfer:
    if the twin predicts `twin.L x + ε ≤ limit` and is synced within `ε`,
    then the physical system is guaranteed to satisfy `phys.L x ≤ limit`. -/
theorem twin_safety_transfer {n : Nat} (dt : DigitalTwin n)
    (hsync : IsSynced dt) (x : Fin n) (limit : Int)
    (hsafe : dt.L x + dt.tol ≤ limit) :
    dt.phys.L x ≤ limit := by
  have ex := absInt_bounds (dt.phys.L x - dt.L x)
  have sx : syncError dt x ≤ dt.tol := hsync x
  unfold syncError at sx
  omega

/-- When `dt` is synced within `ε`, the physical error between two twin-optimal
    states is at most `2 * ε`. -/
theorem twin_synced_value_gap_phys {n : Nat} (dt : DigitalTwin n)
    (hsync : IsSynced dt) {x y : Fin n} (heq : dt.L x = dt.L y) :
    absInt (dt.phys.L x - dt.phys.L y) ≤ 2 * dt.tol := by
  have ex := absInt_bounds (dt.phys.L x - dt.L x)
  have ey := absInt_bounds (dt.phys.L y - dt.L y)
  have sx : syncError dt x ≤ dt.tol := hsync x
  have sy : syncError dt y ≤ dt.tol := hsync y
  unfold syncError at sx sy
  unfold absInt
  split <;> omega

/-- Convex macro error bound:
    if every micro pair `(f_phys, f_twin)` agrees within `ε` at `x`
    and weights are nonnegative, then the weighted sums agree within
    `(∑ wᵢ) * ε`. -/
theorem weightedSum_sync_bound {n : Nat}
    (physItems twinItems : List (Int × (Fin n → Int))) (x : Fin n) (ε : Int)
    (hsameW : physItems.map Prod.fst = twinItems.map Prod.fst)
    (hw : ∀ p ∈ physItems, 0 ≤ p.1)
    (hmatch : ∀ i (hi1 : i < physItems.length) (hi2 : i < twinItems.length),
      absInt (physItems[i].2 x - twinItems[i].2 x) ≤ ε) :
    absInt (weightedSum physItems x - weightedSum twinItems x) ≤
      sumInt (physItems.map Prod.fst) * ε := by
  induction physItems generalizing twinItems with
  | nil =>
      cases twinItems with
      | nil => simp [weightedSum, sumInt, absInt]
      | cons _ _ => simp at hsameW
  | cons p ps ih =>
      cases twinItems with
      | nil => simp at hsameW
      | cons q qs =>
          simp only [List.map_cons, List.cons.injEq] at hsameW
          obtain ⟨hwpq, htailW⟩ := hsameW
          simp only [weightedSum, List.map_cons, sumInt]
          have hpw : 0 ≤ p.1 := hw p (List.mem_cons_self ..)
          have hdiff0 : absInt (p.2 x - q.2 x) ≤ ε :=
            hmatch 0 (by simp) (by simp)
          have htail := ih qs htailW
            (fun r hr => hw r (List.mem_cons_of_mem _ hr))
            (fun i hi1 hi2 => hmatch (i + 1) (by simpa using hi1) (by simpa using hi2))
          have hrewrite :
              (p.1 * p.2 x + weightedSum ps x) - (q.1 * q.2 x + weightedSum qs x) =
              p.1 * (p.2 x - q.2 x) + (weightedSum ps x - weightedSum qs x) := by
            rw [← hwpq]
            rw [Int.mul_sub]
            omega
          have hhead : absInt (p.1 * (p.2 x - q.2 x)) ≤ p.1 * ε := by
            have hb := absInt_bounds (p.2 x - q.2 x)
            have hlo : p.1 * (-ε) ≤ p.1 * (p.2 x - q.2 x) :=
              Int.mul_le_mul_of_nonneg_left (by omega) hpw
            have hhi : p.1 * (p.2 x - q.2 x) ≤ p.1 * ε :=
              Int.mul_le_mul_of_nonneg_left (by omega) hpw
            have hneg : p.1 * (-ε) = -(p.1 * ε) := Int.mul_neg p.1 ε
            unfold absInt
            split <;> omega
          rw [hrewrite, Int.add_mul]
          have htri := absInt_add_le (p.1 * (p.2 x - q.2 x)) (weightedSum ps x - weightedSum qs x)
          omega

/-! ## Concrete Verified Digital Twin Example -/

def lineAdj (x y : Fin 4) : Bool :=
  decide (x.val + 1 = y.val ∨ y.val + 1 = x.val)

def nonnegPred (f : Fin 4 → Int) : Bool :=
  allSites (fun x => decide (0 ≤ f x))

def sampleCounter (x : Fin 4) : Int :=
  match x.val with
  | 0 => -1
  | _ => 0

def physSnap : PhysicalSnapshot 4 :=
  { tick := 10
    L := fun x =>
      match x.val with
      | 0 => 5
      | 1 => 2
      | 2 => 3
      | _ => 6 }

def sampleTwin : DigitalTwin 4 :=
  { phys     := physSnap
    twinTick := 10
    L := fun x =>
      match x.val with
      | 0 => 4
      | 1 => 1
      | 2 => 3
      | _ => 5
    x₀   := ⟨1, by decide⟩
    adj  := lineAdj
    K    := 3
    tol  := 1
    C    := nonnegPred
    hTol := by decide }

def driftedTwin : DigitalTwin 4 :=
  { sampleTwin with
    L := fun x =>
      match x.val with
      | 0 => 9   -- error |5 - 9| = 4 > tol = 1
      | 1 => 1
      | 2 => 3
      | _ => 5 }

theorem sample_twin_healthy :
    evaluateTwinStatus sampleTwin sampleCounter = healthyTwinMask := by
  decide

theorem sample_twin_no_drift :
    hasDrift sampleTwin = false := by
  decide

theorem drifted_twin_triggers_alarm :
    hasDrift driftedTwin = true := by
  decide

theorem resynced_twin_clears_drift :
    hasDrift (syncFromPhysical driftedTwin ⟨1, by decide⟩) = false := by
  decide

end MetaAxiomsTwin
