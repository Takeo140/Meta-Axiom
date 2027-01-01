/-
  Meta-Axioms — Digital / Discrete Version (`MetaAxiomsDigital`)

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
  All four axioms (A1–A4) are expressed over finite sites `Fin n`,
  exact integers `Int`, `Nat`, `Bool`, and a 4-bit verification mask `BitVec 4`.
-/

namespace MetaAxiomsDigital

/-! ## Verification Bitmask (A1–A4) -/

abbrev AxiomMask := BitVec 4

def bitA1 : AxiomMask := 0b0001#4  -- Extremum principle
def bitA2 : AxiomMask := 0b0010#4  -- Discrete Lipschitz / neighborhood regularity
def bitA3 : AxiomMask := 0b0100#4  -- Non-vacuous logical consistency
def bitA4 : AxiomMask := 0b1000#4  -- Convex hierarchical macro structure
def allAxiomsMask : AxiomMask := bitA1 ||| bitA2 ||| bitA3 ||| bitA4

/-! ## A1: Discrete Extremum Principle -/

def IsMinimalD {n : Nat} (L : Fin n → Int) (x₀ : Fin n) : Prop :=
  ∀ x : Fin n, L x₀ ≤ L x

def isMinimalBool {n : Nat} (L : Fin n → Int) (x₀ : Fin n) : Bool :=
  (List.finRange n).all (fun x => decide (L x₀ ≤ L x))

def StrictMinimalD {n : Nat} (L : Fin n → Int) (x₀ : Fin n) : Prop :=
  ∀ x : Fin n, x ≠ x₀ → L x₀ < L x

/-! ## A2: Discrete Topological Minimum (Graph-Lipschitz Continuity) -/

def absInt (z : Int) : Int :=
  if 0 ≤ z then z else -z

/-- `L` is `K`-Lipschitz on an adjacency relation `adj` (discrete analog of continuity). -/
def IsDiscreteContinuous {n : Nat} (adj : Fin n → Fin n → Bool) (K : Int)
    (L : Fin n → Int) : Prop :=
  ∀ x y : Fin n, adj x y = true → absInt (L x - L y) ≤ K

def isDiscreteContinuousBool {n : Nat} (adj : Fin n → Fin n → Bool) (K : Int)
    (L : Fin n → Int) : Bool :=
  (List.finRange n).all fun x =>
    (List.finRange n).all fun y =>
      !adj x y || decide (absInt (L x - L y) ≤ K)

structure DiscreteTopMin (n : Nat) where
  L    : Fin n → Int
  x₀   : Fin n
  adj  : Fin n → Fin n → Bool
  K    : Int
  hK   : 0 ≤ K
  hL   : IsDiscreteContinuous adj K L
  hMin : IsMinimalD L x₀

/-! ## A3: Decidable Non-Vacuous Consistency -/

structure IsConsistentD {n : Nat}
    (C : (Fin n → Int) → Bool)
    (F : Fin n → Int) : Prop where
  holds       : C F = true
  falsifiable : ∃ G : Fin n → Int, C G = false

/-! ## A4: Discrete Convex Hierarchical Macro Structure -/

/-- Sum of integer list. -/
def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

/-- Weighted sum `∑ wᵢ * fᵢ(x)`. -/
def weightedSum {n : Nat} (pairs : List (Int × (Fin n → Int))) (x : Fin n) : Int :=
  match pairs with
  | [] => 0
  | (w, f) :: rest => w * f x + weightedSum rest x

/-- Exact integer-weight convex combination (`wᵢ ≥ 0`, `∑ wᵢ = W > 0`).
    Represents `MacroFunction = (∑ wᵢ Fᵢ) / W` without floating-point error. -/
structure HierarchicalMacroD (n : Nat) where
  weightSum : Int
  items     : List (Int × (Fin n → Int))
  hWPos     : 0 < weightSum
  hNonNeg   : ∀ p ∈ items, 0 ≤ p.1
  hSum      : sumInt (items.map Prod.fst) = weightSum

/-- Scaled macro numerator `∑ wᵢ * Fᵢ(x) = W * Macro(x)`. -/
def MacroNumer {n : Nat} (H : HierarchicalMacroD n) (x : Fin n) : Int :=
  weightedSum H.items x

/-- Integer floor macro value `(∑ wᵢ * Fᵢ(x)) / W`. -/
def MacroValue {n : Nat} (H : HierarchicalMacroD n) (x : Fin n) : Int :=
  MacroNumer H x / H.weightSum

/-! ## Integrated Digital Framework -/

structure IntegratedFrameworkD (n : Nat) where
  tm : DiscreteTopMin n
  C  : (Fin n → Int) → Bool
  F  : Fin n → Int
  hC : IsConsistentD C F
  H  : HierarchicalMacroD n

def IsRealizationD {n : Nat} (M : IntegratedFrameworkD n) (x₀ : Fin n) : Prop :=
  M.tm.x₀ = x₀

def verifyFrameworkMask {n : Nat} (M : IntegratedFrameworkD n)
    (counterexample : Fin n → Int) : AxiomMask :=
  let a1 := isMinimalBool M.tm.L M.tm.x₀
  let a2 := isDiscreteContinuousBool M.tm.adj M.tm.K M.tm.L
  let a3 := M.C M.F && !M.C counterexample
  let a4 := decide (0 < M.H.weightSum) &&
            M.H.items.all (fun p => decide (0 ≤ p.1)) &&
            decide (sumInt (M.H.items.map Prod.fst) = M.H.weightSum)
  (if a1 then bitA1 else 0#4) |||
  (if a2 then bitA2 else 0#4) |||
  (if a3 then bitA3 else 0#4) |||
  (if a4 then bitA4 else 0#4)

/-! ## Core Theorems (Lean 4 Core Only, Zero `sorry`) -/

theorem minimal_value_unique_d {n : Nat} {L : Fin n → Int} {x y : Fin n}
    (hx : IsMinimalD L x) (hy : IsMinimalD L y) : L x = L y := by
  have h1 := hx y
  have h2 := hy x
  omega

theorem minimal_add_const_d {n : Nat} {L : Fin n → Int} {x₀ : Fin n} (c : Int)
    (h : IsMinimalD L x₀) : IsMinimalD (fun x => L x + c) x₀ := by
  intro x
  have := h x
  omega

theorem minimal_nonneg_scale_d {n : Nat} {L : Fin n → Int} {x₀ : Fin n} {c : Int}
    (hc : 0 ≤ c) (h : IsMinimalD L x₀) : IsMinimalD (fun x => c * L x) x₀ := by
  intro x
  exact Int.mul_le_mul_of_nonneg_left (h x) hc

theorem minimal_add_d {n : Nat} {L₁ L₂ : Fin n → Int} {x₀ : Fin n}
    (h₁ : IsMinimalD L₁ x₀) (h₂ : IsMinimalD L₂ x₀) :
    IsMinimalD (fun x => L₁ x + L₂ x) x₀ := by
  intro x
  have := h₁ x
  have := h₂ x
  omega

theorem strict_minimal_unique_d {n : Nat} {L : Fin n → Int} {x₁ x₂ : Fin n}
    (h₁ : StrictMinimalD L x₁) (h₂ : StrictMinimalD L x₂) : x₁ = x₂ := by
  by_cases h : x₁ = x₂
  · exact h
  · have hlt1 := h₁ x₂ (fun heq => h heq.symm)
    have hlt2 := h₂ x₁ h
    omega

theorem consistent_not_trivial_d {n : Nat} {C : (Fin n → Int) → Bool} {F : Fin n → Int}
    (h : IsConsistentD C F) : ¬ (∀ G : Fin n → Int, C G = true) := by
  intro hall
  obtain ⟨G, hG⟩ := h.falsifiable
  have ht := hall G
  rw [hG] at ht
  exact Bool.noConfusion ht

theorem consistent_exists_distinct_d {n : Nat} {C : (Fin n → Int) → Bool} {F : Fin n → Int}
    (h : IsConsistentD C F) : ∃ G : Fin n → Int, G ≠ F ∧ C G = false := by
  obtain ⟨G, hG⟩ := h.falsifiable
  refine ⟨G, ?_, hG⟩
  intro heq
  subst heq
  rw [h.holds] at hG
  exact Bool.noConfusion hG

theorem consistent_conj_left_d {n : Nat} {C₁ C₂ : (Fin n → Int) → Bool} {F : Fin n → Int}
    (h₁ : IsConsistentD C₁ F) (h₂ : C₂ F = true) :
    IsConsistentD (fun G => C₁ G && C₂ G) F where
  holds := by simp [h₁.holds, h₂]
  falsifiable := by
    obtain ⟨G, hG⟩ := h₁.falsifiable
    exact ⟨G, by simp [hG]⟩

/-! ### Helper Lemmas for A4 Weighted Sums -/

lemma weightedSum_nonneg {n : Nat} (items : List (Int × (Fin n → Int))) (x : Fin n)
    (hw : ∀ p ∈ items, 0 ≤ p.1)
    (hf : ∀ p ∈ items, 0 ≤ p.2 x) :
    0 ≤ weightedSum items x := by
  induction items with
  | nil => simp [weightedSum]
  | cons p rest ih =>
      simp only [weightedSum]
      have hp_w : 0 ≤ p.1 := hw p (List.mem_cons_self ..)
      have hp_f : 0 ≤ p.2 x := hf p (List.mem_cons_self ..)
      have hterm : 0 ≤ p.1 * p.2 x := Int.mul_nonneg hp_w hp_f
      have hrest : 0 ≤ weightedSum rest x :=
        ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
           (fun q hq => hf q (List.mem_cons_of_mem _ hq))
      omega

lemma weightedSum_const {n : Nat} (items : List (Int × (Fin n → Int))) (x : Fin n) (c : Int)
    (hf : ∀ p ∈ items, p.2 x = c) :
    weightedSum items x = sumInt (items.map Prod.fst) * c := by
  induction items with
  | nil => simp [weightedSum, sumInt]
  | cons p rest ih =>
      simp only [weightedSum, List.map_cons, sumInt]
      have hp : p.2 x = c := hf p (List.mem_cons_self ..)
      have hrest := ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
      rw [hp, hrest, Int.add_mul]

lemma weightedSum_le_bound {n : Nat} (items : List (Int × (Fin n → Int))) (x : Fin n) (M : Int)
    (hw : ∀ p ∈ items, 0 ≤ p.1)
    (hf : ∀ p ∈ items, p.2 x ≤ M) :
    weightedSum items x ≤ sumInt (items.map Prod.fst) * M := by
  induction items with
  | nil => simp [weightedSum, sumInt]
  | cons p rest ih =>
      simp only [weightedSum, List.map_cons, sumInt]
      have hp_w : 0 ≤ p.1 := hw p (List.mem_cons_self ..)
      have hp_f : p.2 x ≤ M := hf p (List.mem_cons_self ..)
      have hterm : p.1 * p.2 x ≤ p.1 * M := Int.mul_le_mul_of_nonneg_left hp_f hp_w
      have hrest := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
                       (fun q hq => hf q (List.mem_cons_of_mem _ hq))
      rw [Int.add_mul]
      omega

lemma bound_le_weightedSum {n : Nat} (items : List (Int × (Fin n → Int))) (x : Fin n) (m : Int)
    (hw : ∀ p ∈ items, 0 ≤ p.1)
    (hf : ∀ p ∈ items, m ≤ p.2 x) :
    sumInt (items.map Prod.fst) * m ≤ weightedSum items x := by
  induction items with
  | nil => simp [weightedSum, sumInt]
  | cons p rest ih =>
      simp only [weightedSum, List.map_cons, sumInt]
      have hp_w : 0 ≤ p.1 := hw p (List.mem_cons_self ..)
      have hp_f : m ≤ p.2 x := hf p (List.mem_cons_self ..)
      have hterm : p.1 * m ≤ p.1 * p.2 x := Int.mul_le_mul_of_nonneg_left hp_f hp_w
      have hrest := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
                       (fun q hq => hf q (List.mem_cons_of_mem _ hq))
      rw [Int.add_mul]
      omega

lemma weightedSum_minimal {n : Nat} (items : List (Int × (Fin n → Int))) {x₀ : Fin n}
    (hw : ∀ p ∈ items, 0 ≤ p.1)
    (hmin : ∀ p ∈ items, IsMinimalD p.2 x₀) :
    IsMinimalD (weightedSum items) x₀ := by
  intro x
  induction items with
  | nil => simp [weightedSum]
  | cons p rest ih =>
      simp only [weightedSum]
      have hp_w : 0 ≤ p.1 := hw p (List.mem_cons_self ..)
      have hp_m : p.2 x₀ ≤ p.2 x := hmin p (List.mem_cons_self ..) x
      have hterm : p.1 * p.2 x₀ ≤ p.1 * p.2 x := Int.mul_le_mul_of_nonneg_left hp_m hp_w
      have hrest := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
                       (fun q hq => hmin q (List.mem_cons_of_mem _ hq))
      omega

theorem macro_nonneg_d {n : Nat} (H : HierarchicalMacroD n) (x : Fin n)
    (hf : ∀ p ∈ H.items, 0 ≤ p.2 x) : 0 ≤ MacroNumer H x :=
  weightedSum_nonneg H.items x H.hNonNeg hf

theorem macro_const_d {n : Nat} (H : HierarchicalMacroD n) (x : Fin n) (c : Int)
    (hf : ∀ p ∈ H.items, p.2 x = c) : MacroNumer H x = H.weightSum * c := by
  unfold MacroNumer
  rw [weightedSum_const H.items x c hf, H.hSum]

theorem macro_le_of_micro_le_d {n : Nat} (H : HierarchicalMacroD n) (x : Fin n) (M : Int)
    (hf : ∀ p ∈ H.items, p.2 x ≤ M) : MacroNumer H x ≤ H.weightSum * M := by
  unfold MacroNumer
  calc weightedSum H.items x
      ≤ sumInt (H.items.map Prod.fst) * M := weightedSum_le_bound H.items x M H.hNonNeg hf
    _ = H.weightSum * M := by rw [H.hSum]

theorem le_macro_of_le_micro_d {n : Nat} (H : HierarchicalMacroD n) (x : Fin n) (m : Int)
    (hf : ∀ p ∈ H.items, m ≤ p.2 x) : H.weightSum * m ≤ MacroNumer H x := by
  unfold MacroNumer
  calc H.weightSum * m
      = sumInt (H.items.map Prod.fst) * m := by rw [H.hSum]
    _ ≤ weightedSum H.items x := bound_le_weightedSum H.items x m H.hNonNeg hf

/-- A1 + A4 bridge: if every micro function attains its minimum at `x₀`, so does `MacroNumer`. -/
theorem macro_preserves_minimal_d {n : Nat} (H : HierarchicalMacroD n) {x₀ : Fin n}
    (hmin : ∀ p ∈ H.items, IsMinimalD p.2 x₀) :
    IsMinimalD (MacroNumer H) x₀ :=
  weightedSum_minimal H.items H.hNonNeg hmin

/-- Realization guarantees A1 minimality. -/
theorem realization_is_minimal_d {n : Nat} (M : IntegratedFrameworkD n) (x₀ : Fin n)
    (hR : IsRealizationD M x₀) : IsMinimalD M.tm.L x₀ := by
  rw [← hR]
  exact M.tm.hMin

/-! ## Concrete Verified Digital Example -/

def lineAdj (x y : Fin 4) : Bool :=
  decide (x.val + 1 = y.val ∨ y.val + 1 = x.val)

def sampleLoss (x : Fin 4) : Int :=
  match x.val with
  | 0 => 4
  | 1 => 1
  | 2 => 2
  | _ => 5

def sampleCounter (x : Fin 4) : Int :=
  match x.val with
  | 0 => -1
  | _ => 0

def sampleNonnegPred (f : Fin 4 → Int) : Bool :=
  (List.finRange 4).all (fun x => decide (0 ≤ f x))

def sampleTopMin : DiscreteTopMin 4 where
  L    := sampleLoss
  x₀   := ⟨1, by decide⟩
  adj  := lineAdj
  K    := 3
  hK   := by decide
  hL   := by
    intro x y hxy
    revert x y hxy
    decide
  hMin := by
    intro x
    revert x
    decide

def sampleMacro : HierarchicalMacroD 4 where
  weightSum := 4
  items     := [(1, fun _ => 2), (3, sampleLoss)]
  hWPos     := by decide
  hNonNeg   := by decide
  hSum      := by decide

def sampleFramework : IntegratedFrameworkD 4 where
  tm := sampleTopMin
  C  := sampleNonnegPred
  F  := sampleLoss
  hC := {
    holds := by decide
    falsifiable := ⟨sampleCounter, by decide⟩
  }
  H  := sampleMacro

theorem sample_framework_all_axioms_pass :
    verifyFrameworkMask sampleFramework sampleCounter = allAxiomsMask := by
  decide

end MetaAxiomsDigital
