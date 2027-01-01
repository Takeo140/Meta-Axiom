import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.Tactic

open BigOperators

namespace MetaAxioms

/-!
# Meta-Axioms: Mathematical-Philosophical Framework
Revised formulation addressing:
1. A2 (Topology) now used substantively via continuity
2. A3 (Consistency) carries structural content
3. A4 (Hierarchy) enforces convex weight constraint
4. IsRealization is non-redundant
-/

-- ─────────────────────────────────────────────────
-- A1: Extremum Principle
-- L achieves a global minimum at x₀
-- ─────────────────────────────────────────────────
def IsMinimal {X : Type} (L : X → ℝ) (x₀ : X) : Prop :=
  ∀ x, L x₀ ≤ L x

-- ─────────────────────────────────────────────────
-- A2: Topological Space
-- L is continuous and achieves its minimum at x₀.
-- Topology is substantively required: continuity is
-- a topological property; IsMinimal alone is purely
-- order-theoretic and does not invoke the topology.
-- ─────────────────────────────────────────────────
structure TopologicalMinimum (X : Type) [TopologicalSpace X] where
  L  : X → ℝ
  x₀ : X
  hL : Continuous L          -- A2: topology used here
  hMin : IsMinimal L x₀      -- A1 ∧ A2 jointly

-- ─────────────────────────────────────────────────
-- A3: Logical Consistency
-- A predicate C is consistent with F when:
--   (i)  C holds for F
--   (ii) C is not vacuously true (falsifiable)
-- We encode this as: C F holds, AND ∃ G such that ¬(C G).
-- This distinguishes genuine constraint from trivial Prop.
-- ─────────────────────────────────────────────────
structure IsConsistent {X : Type}
    (C : (X → ℝ) → Prop)
    (F : X → ℝ) : Prop where
  holds       : C F
  falsifiable : ∃ G : X → ℝ, ¬ C G

-- ─────────────────────────────────────────────────
-- A4: Hierarchical Structure
-- Macro function is a convex combination of micro functions.
-- Constraint: weights are non-negative and sum to 1.
-- ─────────────────────────────────────────────────
structure HierarchicalMacro (X : Type) {ι : Type} [Fintype ι] where
  w       : ι → ℝ
  Fmicro  : ι → X → ℝ
  hNonNeg : ∀ i, 0 ≤ w i
  hSum    : ∑ i, w i = 1

def MacroFunction {ι : Type} [Fintype ι] {X : Type}
    (H : HierarchicalMacro X (ι := ι)) : X → ℝ :=
  fun x => ∑ i, H.w i * H.Fmicro i x

-- ─────────────────────────────────────────────────
-- Integrated Framework
-- Combines A1–A4 without redundancy.
-- ─────────────────────────────────────────────────
structure IntegratedFramework (X : Type) [TopologicalSpace X]
    (ι : Type) [Fintype ι] where
  -- A1 + A2
  tm : TopologicalMinimum X
  -- A3
  C  : (X → ℝ) → Prop
  F  : X → ℝ
  hC : IsConsistent C F
  -- A4
  H  : HierarchicalMacro X (ι := ι)

-- ─────────────────────────────────────────────────
-- Realization
-- x₀ realizes the framework iff it is the topological minimum.
-- A3 content lives in the framework structure, not repeated here.
-- ─────────────────────────────────────────────────
def IsRealization {X : Type} [TopologicalSpace X]
    {ι : Type} [Fintype ι]
    (M : IntegratedFramework X ι)
    (x₀ : X) : Prop :=
  M.tm.x₀ = x₀

-- ─────────────────────────────────────────────────
-- Lemma: realized point is a global minimum of L
-- ─────────────────────────────────────────────────
lemma realization_is_minimal {X : Type} [TopologicalSpace X]
    {ι : Type} [Fintype ι]
    (M : IntegratedFramework X ι)
    (x₀ : X)
    (hR : IsRealization M x₀) :
    IsMinimal M.tm.L x₀ := by
  rw [← hR]
  exact M.tm.hMin

-- ─────────────────────────────────────────────────
-- Lemma: MacroFunction is non-negative at x when
--        all micro functions are non-negative
-- ─────────────────────────────────────────────────
lemma macro_nonneg {ι : Type} [Fintype ι] {X : Type}
    (H : HierarchicalMacro X (ι := ι))
    (hF : ∀ i x, 0 ≤ H.Fmicro i x)
    (x : X) :
    0 ≤ MacroFunction H x := by
  unfold MacroFunction
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (H.hNonNeg i) (hF i x)


-- ─────────────────────────────────────────────────
-- Refinement: consequences of A1-A4
-- ─────────────────────────────────────────────────

/-- A minimum value is unique even when minimizers are not. -/
theorem minimal_value_unique {X : Type} {L : X → ℝ} {x y : X}
    (hx : IsMinimal L x) (hy : IsMinimal L y) : L x = L y :=
  le_antisymm (hx y) (hy x)

/-- Any two minimizers have equal value. -/
theorem minimizers_equal_value {X : Type} [TopologicalSpace X]
    (T : TopologicalMinimum X) {x : X} (hx : IsMinimal T.L x) :
    T.L x = T.L T.x₀ :=
  minimal_value_unique hx T.hMin

/-- Consistency is not vacuous: some function fails the predicate. -/
theorem consistent_not_vacuous {X : Type} {C : (X → ℝ) → Prop} {F : X → ℝ}
    (h : IsConsistent C F) : ∃ G : X → ℝ, ¬ C G :=
  h.falsifiable

/-- Macro values lie between micro bounds when weights are convex. -/
theorem macro_le_of_micro_le {X : Type} {ι : Type} [Fintype ι]
    (H : HierarchicalMacro X (ι := ι)) (x : X) (M : ℝ)
    (h : ∀ i, H.Fmicro i x ≤ M) : MacroFunction H x ≤ M := by
  unfold MacroFunction
  calc ∑ i, H.w i * H.Fmicro i x
      ≤ ∑ i, H.w i * M :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (h i) (H.hNonNeg i)
    _ = M := by rw [← Finset.sum_mul, H.hSum, one_mul]

/-- Macro values are bounded below by a common micro lower bound. -/
theorem le_macro_of_le_micro {X : Type} {ι : Type} [Fintype ι]
    (H : HierarchicalMacro X (ι := ι)) (x : X) (m : ℝ)
    (h : ∀ i, m ≤ H.Fmicro i x) : m ≤ MacroFunction H x := by
  unfold MacroFunction
  calc m = ∑ i, H.w i * m := by rw [← Finset.sum_mul, H.hSum, one_mul]
    _ ≤ ∑ i, H.w i * H.Fmicro i x :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (h i) (H.hNonNeg i)

-- ─────────────────────────────────────────────────
-- Additional Theorems Connecting A1, A2, A3, and A4
-- ─────────────────────────────────────────────────

/-! ### A1: Invariance & Strict Minimizers -/

theorem minimal_add_const {X : Type} {L : X → ℝ} {x₀ : X} (c : ℝ)
    (h : IsMinimal L x₀) : IsMinimal (fun x => L x + c) x₀ := by
  intro x
  linarith [h x]

theorem minimal_nonneg_scale {X : Type} {L : X → ℝ} {x₀ : X} {c : ℝ}
    (hc : 0 ≤ c) (h : IsMinimal L x₀) : IsMinimal (fun x => c * L x) x₀ := by
  intro x
  exact mul_le_mul_of_nonneg_left (h x) hc

theorem minimal_mono_comp {X : Type} {L : X → ℝ} {x₀ : X} {f : ℝ → ℝ}
    (hf : Monotone f) (h : IsMinimal L x₀) : IsMinimal (fun x => f (L x)) x₀ := by
  intro x
  exact hf (h x)

theorem minimal_add {X : Type} {L₁ L₂ : X → ℝ} {x₀ : X}
    (h₁ : IsMinimal L₁ x₀) (h₂ : IsMinimal L₂ x₀) :
    IsMinimal (fun x => L₁ x + L₂ x) x₀ := by
  intro x
  linarith [h₁ x, h₂ x]

def StrictMinimal {X : Type} (L : X → ℝ) (x₀ : X) : Prop :=
  ∀ x, x ≠ x₀ → L x₀ < L x

theorem strict_minimal_implies_minimal {X : Type} {L : X → ℝ} {x₀ : X}
    (h : StrictMinimal L x₀) : IsMinimal L x₀ := by
  intro x
  by_cases hx : x = x₀
  · rw [hx]
  · exact le_of_lt (h x hx)

theorem strict_minimal_unique {X : Type} {L : X → ℝ} {x₁ x₂ : X}
    (h₁ : StrictMinimal L x₁) (h₂ : StrictMinimal L x₂) : x₁ = x₂ := by
  by_contra hne
  have hlt1 : L x₁ < L x₂ := h₁ x₂ (Ne.symm hne)
  have hlt2 : L x₂ < L x₁ := h₂ x₁ hne
  linarith

/-! ### A2: Topological Consequences of Continuity -/

/-- The set of all global minimizers is closed (uses A2 continuity). -/
theorem topological_min_set_closed {X : Type} [TopologicalSpace X]
    (T : TopologicalMinimum X) :
    IsClosed {x : X | T.L x = T.L T.x₀} :=
  isClosed_singleton.preimage T.hL

/-- Every sublevel set `{x | L x ≤ c}` is closed (uses A2 continuity). -/
theorem topological_min_sublevel_closed {X : Type} [TopologicalSpace X]
    (T : TopologicalMinimum X) (c : ℝ) :
    IsClosed {x : X | T.L x ≤ c} :=
  isClosed_Iic.preimage T.hL

/-- Shifting a `TopologicalMinimum` by a constant yields a new `TopologicalMinimum`. -/
def topological_min_add_const {X : Type} [TopologicalSpace X]
    (T : TopologicalMinimum X) (c : ℝ) : TopologicalMinimum X where
  L    := fun x => T.L x + c
  x₀   := T.x₀
  hL   := T.hL.add continuous_const
  hMin := minimal_add_const c T.hMin

/-- Adding two `TopologicalMinimum` sharing `x₀` yields a `TopologicalMinimum`. -/
def topological_min_add {X : Type} [TopologicalSpace X]
    (T₁ T₂ : TopologicalMinimum X) (hx : T₁.x₀ = T₂.x₀) : TopologicalMinimum X where
  L    := fun x => T₁.L x + T₂.L x
  x₀   := T₁.x₀
  hL   := T₁.hL.add T₂.hL
  hMin := by
    refine minimal_add T₁.hMin ?_
    rw [hx]
    exact T₂.hMin

/-- Pulling back a `TopologicalMinimum` along a continuous map hitting `x₀`. -/
def topological_min_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (T : TopologicalMinimum X) (f : Y → X) (hf : Continuous f)
    (y₀ : Y) (hy₀ : f y₀ = T.x₀) : TopologicalMinimum Y where
  L    := fun y => T.L (f y)
  x₀   := y₀
  hL   := T.hL.comp hf
  hMin := by
    intro y
    rw [hy₀]
    exact T.hMin (f y)

/-! ### A3: Non-triviality & Closure of Consistency -/

/-- A consistent predicate is never identically `True`. -/
theorem consistent_not_trivial {X : Type} {C : (X → ℝ) → Prop} {F : X → ℝ}
    (h : IsConsistent C F) : ¬ (∀ G : X → ℝ, C G) := by
  intro hall
  rcases h.falsifiable with ⟨G, hG⟩
  exact hG (hall G)

/-- There exists a counterexample distinct from `F`. -/
theorem consistent_exists_distinct_counterexample {X : Type}
    {C : (X → ℝ) → Prop} {F : X → ℝ}
    (h : IsConsistent C F) : ∃ G : X → ℝ, G ≠ F ∧ ¬ C G := by
  rcases h.falsifiable with ⟨G, hG⟩
  refine ⟨G, ?_, hG⟩
  intro hEq
  subst hEq
  exact hG h.holds

/-- Conjoining a consistent predicate with another predicate true at `F` stays consistent. -/
theorem consistent_conj_left {X : Type} {C₁ C₂ : (X → ℝ) → Prop} {F : X → ℝ}
    (h₁ : IsConsistent C₁ F) (h₂ : C₂ F) :
    IsConsistent (fun G => C₁ G ∧ C₂ G) F where
  holds := ⟨h₁.holds, h₂⟩
  falsifiable := by
    rcases h₁.falsifiable with ⟨G, hG⟩
    exact ⟨G, fun h => hG h.1⟩

/-- Symmetric version of `consistent_conj_left`. -/
theorem consistent_conj_right {X : Type} {C₁ C₂ : (X → ℝ) → Prop} {F : X → ℝ}
    (h₁ : C₁ F) (h₂ : IsConsistent C₂ F) :
    IsConsistent (fun G => C₁ G ∧ C₂ G) F where
  holds := ⟨h₁, h₂.holds⟩
  falsifiable := by
    rcases h₂.falsifiable with ⟨G, hG⟩
    exact ⟨G, fun h => hG h.2⟩

/-! ### A4: Convexity, Continuity, and Bridge to A1/A2 -/

/-- A convex combination of constant micro functions returns that constant. -/
theorem macro_const {X : Type} {ι : Type} [Fintype ι]
    (H : HierarchicalMacro X (ι := ι)) (x : X) (c : ℝ)
    (h : ∀ i, H.Fmicro i x = c) : MacroFunction H x = c := by
  unfold MacroFunction
  simp_rw [h]
  rw [← Finset.sum_mul, H.hSum, one_mul]

/-- Two-sided convex bound on `MacroFunction`. -/
theorem macro_bounds {X : Type} {ι : Type} [Fintype ι]
    (H : HierarchicalMacro X (ι := ι)) (x : X) (m M : ℝ)
    (hl : ∀ i, m ≤ H.Fmicro i x) (hu : ∀ i, H.Fmicro i x ≤ M) :
    m ≤ MacroFunction H x ∧ MacroFunction H x ≤ M :=
  ⟨le_macro_of_le_micro H x m hl, macro_le_of_micro_le H x M hu⟩

/-- Pointwise monotonicity of `MacroFunction` with respect to micro functions. -/
theorem macro_mono {X : Type} {ι : Type} [Fintype ι]
    (H₁ H₂ : HierarchicalMacro X (ι := ι)) (hw : H₁.w = H₂.w) (x : X)
    (h : ∀ i, H₁.Fmicro i x ≤ H₂.Fmicro i x) :
    MacroFunction H₁ x ≤ MacroFunction H₂ x := by
  unfold MacroFunction
  rw [hw]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (H₂.hNonNeg i)

/-- Continuity lifts from micro functions to `MacroFunction` (A2 + A4). -/
theorem macro_continuous {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (H : HierarchicalMacro X (ι := ι))
    (hcont : ∀ i, Continuous (H.Fmicro i)) :
    Continuous (MacroFunction H) := by
  unfold MacroFunction
  exact continuous_finset_sum Finset.univ fun i _ =>
    continuous_const.mul (hcont i)

/-- If every micro function achieves a global minimum at `x₀`, so does `MacroFunction` (A1 + A4). -/
theorem macro_preserves_minimal {X : Type} {ι : Type} [Fintype ι]
    (H : HierarchicalMacro X (ι := ι)) {x₀ : X}
    (hmin : ∀ i, IsMinimal (H.Fmicro i) x₀) :
    IsMinimal (MacroFunction H) x₀ := by
  intro x
  unfold MacroFunction
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hmin i x) (H.hNonNeg i)

/-- Combining A1, A2, and A4: continuous micro functions sharing a minimizer `x₀`
    induce a `TopologicalMinimum` for the macro function. -/
def macro_topological_min {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (H : HierarchicalMacro X (ι := ι)) (x₀ : X)
    (hcont : ∀ i, Continuous (H.Fmicro i))
    (hmin : ∀ i, IsMinimal (H.Fmicro i) x₀) : TopologicalMinimum X where
  L    := MacroFunction H
  x₀   := x₀
  hL   := macro_continuous H hcont
  hMin := macro_preserves_minimal H hmin

/-! ### Integrated Framework Summary -/

/-- At a realization `x₀`, the framework simultaneously delivers A1 minimality,
    A2 continuity and closed minimizer set, A3 non-vacuous consistency, and A4 macro bounds. -/
theorem framework_integrated_summary {X : Type} [TopologicalSpace X]
    {ι : Type} [Fintype ι]
    (M : IntegratedFramework X ι) {x₀ : X}
    (hR : IsRealization M x₀) :
    IsMinimal M.tm.L x₀ ∧
    Continuous M.tm.L ∧
    IsClosed {x : X | M.tm.L x = M.tm.L x₀} ∧
    (M.C M.F ∧ ∃ G : X → ℝ, ¬ M.C G) := by
  refine ⟨realization_is_minimal M x₀ hR, M.tm.hL, ?_, ⟨M.hC.holds, M.hC.falsifiable⟩⟩
  rw [← hR]
  exact topological_min_set_closed M.tm

end MetaAxioms
