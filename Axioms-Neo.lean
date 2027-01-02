License Apache 2.0  Takeo Yamamoto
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

-- A1: Extremum Principle
def IsMinimal {X : Type} (L : X → ℝ) (x₀ : X) : Prop :=
  ∀ x, L x₀ ≤ L x

-- A2: Topological Space
structure TopologicalMinimum (X : Type) [TopologicalSpace X] where
  L    : X → ℝ
  x₀   : X
  hL   : Continuous L
  hMin : IsMinimal L x₀

-- A3: Logical Consistency (with falsifiability)
structure IsConsistent {X : Type}
    (C : (X → ℝ) → Prop)
    (F : X → ℝ) : Prop where
  holds       : C F
  falsifiable : ∃ G : X → ℝ, ¬ C G

-- A4: Hierarchical Structure (convex combination)
structure HierarchicalMacro (X : Type) {ι : Type} [Fintype ι] where
  w       : ι → ℝ
  Fmicro  : ι → X → ℝ
  hNonNeg : ∀ i, 0 ≤ w i
  hSum    : ∑ i, w i = 1

def MacroFunction {ι : Type} [Fintype ι] {X : Type}
    (H : HierarchicalMacro X (ι := ι)) : X → ℝ :=
  fun x => ∑ i, H.w i * H.Fmicro i x

-- Integrated Framework (A1–A4)
structure IntegratedFramework (X : Type) [TopologicalSpace X]
    (ι : Type) [Fintype ι] where
  tm : TopologicalMinimum X
  C  : (X → ℝ) → Prop
  F  : X → ℝ
  hC : IsConsistent C F
  H  : HierarchicalMacro X (ι := ι)

-- Realization
def IsRealization {X : Type} [TopologicalSpace X]
    {ι : Type} [Fintype ι]
    (M : IntegratedFramework X ι)
    (x₀ : X) : Prop :=
  M.tm.x₀ = x₀

lemma realization_is_minimal {X : Type} [TopologicalSpace X]
    {ι : Type} [Fintype ι]
    (M : IntegratedFramework X ι)
    (x₀ : X)
    (hR : IsRealization M x₀) :
    IsMinimal M.tm.L x₀ := by
  rw [← hR]
  exact M.tm.hMin

lemma macro_nonneg {ι : Type} [Fintype ι] {X : Type}
    (H : HierarchicalMacro X (ι := ι))
    (hF : ∀ i x, 0 ≤ H.Fmicro i x)
    (x : X) :
    0 ≤ MacroFunction H x := by
  unfold MacroFunction
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (H.hNonNeg i) (hF i x)

theorem minimal_value_unique {X : Type} {L : X → ℝ} {x y : X}
    (hx : IsMinimal L x) (hy : IsMinimal L y) : L x = L y :=
  le_antisymm (hx y) (hy x)

theorem minimizers_equal_value {X : Type} [TopologicalSpace X]
    (T : TopologicalMinimum X) {x : X} (hx : IsMinimal T.L x) :
    T.L x = T.L T.x₀ :=
  minimal_value_unique hx T.hMin

theorem consistent_not_vacuous {X : Type} {C : (X → ℝ) → Prop} {F : X → ℝ}
    (h : IsConsistent C F) : ∃ G : X → ℝ, ¬ C G :=
  h.falsifiable

theorem macro_le_of_micro_le {X : Type} {ι : Type} [Fintype ι]
    (H : HierarchicalMacro X (ι := ι)) (x : X) (M : ℝ)
    (h : ∀ i, H.Fmicro i x ≤ M) : MacroFunction H x ≤ M := by
  unfold MacroFunction
  calc ∑ i, H.w i * H.Fmicro i x
      ≤ ∑ i, H.w i * M :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (h i) (H.hNonNeg i)
    _ = M := by rw [← Finset.sum_mul, H.hSum, one_mul]

theorem le_macro_of_le_micro {X : Type} {ι : Type} [Fintype ι]
    (H : HierarchicalMacro X (ι := ι)) (x : X) (m : ℝ)
    (h : ∀ i, m ≤ H.Fmicro i x) : m ≤ MacroFunction H x := by
  unfold MacroFunction
  calc m = ∑ i, H.w i * m := by rw [← Finset.sum_mul, H.hSum, one_mul]
    _ ≤ ∑ i, H.w i * H.Fmicro i x :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (h i) (H.hNonNeg i)

/-!
## Embedding of Scientific Theories into MetaAxioms

Every scientific theory modeled as:
1. A state space `X` with topology and a continuous objective/action/potential
   `objective` attaining a global minimum at an equilibrium/ground state `eqState`,
2. A falsifiable empirical law `law` satisfied by a model function `model`
   and violated by at least one conceivable counterexample `counterexample`,
3. A finite family of micro-observables `micro` aggregated via non-negative
   (unnormalized) weights `rawWeights` with strictly positive total weight
   (e.g., Boltzmann weights, mole fractions, population frequencies, loss weights),

embeds canonically into `IntegratedFramework` by normalizing the weights.
-/

structure ScientificTheory (X : Type) [TopologicalSpace X]
    (ι : Type) [Fintype ι] where
  -- Variational / optimization / equilibrium principle
  objective        : X → ℝ
  eqState          : X
  hContinuous      : Continuous objective
  hGlobalMin       : ∀ x, objective eqState ≤ objective x
  -- Popperian falsifiable law
  law              : (X → ℝ) → Prop
  model            : X → ℝ
  counterexample   : X → ℝ
  hSatisfied       : law model
  hRefutable       : ¬ law counterexample
  -- Micro-to-macro aggregation with unnormalized non-negative weights
  rawWeights       : ι → ℝ
  micro            : ι → X → ℝ
  hRawNonNeg       : ∀ i, 0 ≤ rawWeights i
  hRawSumPos       : 0 < ∑ i, rawWeights i

/-- Canonical normalization turns any positive-total non-negative weights
into an A4 `HierarchicalMacro`. -/
noncomputable def ScientificTheory.toHierarchicalMacro
    {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (T : ScientificTheory X ι) : HierarchicalMacro X (ι := ι) where
  w := fun i => T.rawWeights i / ∑ j, T.rawWeights j
  Fmicro := T.micro
  hNonNeg := fun i => div_nonneg (T.hRawNonNeg i) (le_of_lt T.hRawSumPos)
  hSum := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt T.hRawSumPos)

/-- Canonical embedding of any `ScientificTheory` into `IntegratedFramework`. -/
noncomputable def embedScience
    {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (T : ScientificTheory X ι) : IntegratedFramework X ι where
  tm :=
    { L := T.objective
      x₀ := T.eqState
      hL := T.hContinuous
      hMin := T.hGlobalMin }
  C := T.law
  F := T.model
  hC :=
    { holds := T.hSatisfied
      falsifiable := ⟨T.counterexample, T.hRefutable⟩ }
  H := T.toHierarchicalMacro

/-- **Main Embedding Theorem**:
Every `ScientificTheory` is realized inside `MetaAxioms.IntegratedFramework`,
and therefore inherits uniqueness of its equilibrium value, falsifiability of
its law, and convex bounds on its macro observable. -/
theorem science_is_included
    {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
    (T : ScientificTheory X ι) :
    IsRealization (embedScience T) T.eqState ∧
    (∀ x, IsMinimal T.objective x → T.objective x = T.objective T.eqState) ∧
    (∃ G : X → ℝ, ¬ T.law G) ∧
    (∀ x m M,
      (∀ i, T.micro i x ≤ M) →
      (∀ i, m ≤ T.micro i x) →
      m ≤ MacroFunction (embedScience T).H x ∧
      MacroFunction (embedScience T).H x ≤ M) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro x hx
    exact minimizers_equal_value (embedScience T).tm hx
  · exact consistent_not_vacuous (embedScience T).hC
  · intro x m M hUpper hLower
    exact ⟨le_macro_of_le_micro (embedScience T).H x m hLower,
           macro_le_of_micro_le (embedScience T).H x M hUpper⟩

/-!
## Universal Embedding for Untopologized Theories

If a scientific theory specifies only a set of states `X` without a prior
topology, endowing `X` with the discrete topology (`⊥`) makes every objective
function continuous, yielding an embedding into `IntegratedFramework`.
(Note: this uses the trivial discrete topology, so topological continuity
becomes automatic rather than an informative physical restriction.)
-/

theorem untopologized_science_embeds
    {X : Type} {ι : Type} [Fintype ι]
    (objective : X → ℝ) (eqState : X)
    (hMin : ∀ x, objective eqState ≤ objective x)
    (law : (X → ℝ) → Prop) (model counterexample : X → ℝ)
    (hSat : law model) (hRef : ¬ law counterexample)
    (rawWeights : ι → ℝ) (micro : ι → X → ℝ)
    (hRawNonNeg : ∀ i, 0 ≤ rawWeights i)
    (hRawSumPos : 0 < ∑ i, rawWeights i) :
    ∃ (top : TopologicalSpace X) (M : @IntegratedFramework X top ι _),
      @IsRealization X top ι _ M eqState := by
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  let T : ScientificTheory X ι :=
    { objective := objective
      eqState := eqState
      hContinuous := continuous_of_discreteTopology
      hGlobalMin := hMin
      law := law
      model := model
      counterexample := counterexample
      hSatisfied := hSat
      hRefutable := hRef
      rawWeights := rawWeights
      micro := micro
      hRawNonNeg := hRawNonNeg
      hRawSumPos := hRawSumPos }
  exact ⟨⊥, embedScience T, rfl⟩

/-!
## Concrete Discipline Instances
-/

/-- Physics instance: quadratic potential / action minimization `L(x) = x²`,
non-negativity energy law, and equal-weight two-component ensemble. -/
def physicsTheory : ScientificTheory ℝ (Fin 2) where
  objective := fun x => x ^ 2
  eqState := 0
  hContinuous := continuous_pow 2
  hGlobalMin := fun x => by
    change (0 : ℝ) ^ 2 ≤ x ^ 2
    nlinarith
  law := fun ρ => ∀ x, 0 ≤ ρ x
  model := fun x => x ^ 2
  counterexample := fun _ => -1
  hSatisfied := fun x => sq_nonneg x
  hRefutable := by
    intro h
    linarith [h 0]
  rawWeights := fun _ => 1
  micro := fun i x => if i = 0 then x ^ 2 else 2 * x ^ 2
  hRawNonNeg := fun _ => by norm_num
  hRawSumPos := by norm_num

/-- Chemistry instance: Gibbs-like free energy minimum `(x - 1)²` representing
equilibrium concentration, non-negative concentration law, and 1:3 mixture. -/
def chemistryTheory : ScientificTheory ℝ (Fin 2) where
  objective := fun x => (x - 1) ^ 2
  eqState := 1
  hContinuous := (continuous_id.sub continuous_const).pow 2
  hGlobalMin := fun x => by
    change ((1 : ℝ) - 1) ^ 2 ≤ (x - 1) ^ 2
    nlinarith
  law := fun c => ∀ x, 0 ≤ c x
  model := fun x => (x - 1) ^ 2
  counterexample := fun _ => -1
  hSatisfied := fun x => sq_nonneg (x - 1)
  hRefutable := by
    intro h
    linarith [h 0]
  rawWeights := fun i => if i = 0 then 1 else 3
  micro := fun i x => if i = 0 then x else 1 - x
  hRawNonNeg := fun i => by
    fin_cases i <;> norm_num
  hRawSumPos := by norm_num

/-- Information science / ML instance: empirical risk minimization `(θ - 2)²`,
bounded-loss law, and ensemble prediction. -/
def infoScienceTheory : ScientificTheory ℝ (Fin 2) where
  objective := fun θ => (θ - 2) ^ 2
  eqState := 2
  hContinuous := (continuous_id.sub continuous_const).pow 2
  hGlobalMin := fun θ => by
    change ((2 : ℝ) - 2) ^ 2 ≤ (θ - 2) ^ 2
    nlinarith
  law := fun loss => ∃ θ, loss θ = 0
  model := fun θ => (θ - 2) ^ 2
  counterexample := fun _ => 1
  hSatisfied := ⟨2, by norm_num⟩
  hRefutable := by
    intro ⟨_, h⟩
    norm_num at h
  rawWeights := fun i => if i = 0 then 2 else 3
  micro := fun i θ => if i = 0 then θ ^ 2 else (θ - 1) ^ 2
  hRawNonNeg := fun i => by
    fin_cases i <;> norm_num
  hRawSumPos := by norm_num

theorem physics_is_realized :
    IsRealization (embedScience physicsTheory) 0 := rfl

theorem chemistry_is_realized :
    IsRealization (embedScience chemistryTheory) 1 := rfl

theorem info_science_is_realized :
    IsRealization (embedScience infoScienceTheory) 2 := rfl

end MetaAxioms
