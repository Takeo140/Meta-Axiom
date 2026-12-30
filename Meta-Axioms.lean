-- License: Apache-2.0
-- Takeo Yamamoto

import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
open Set

namespace YamamotoMetaAxioms

/-!
# Meta-Axioms as a Formal Lean 4 Framework
Based on "Meta-Axioms as the Conceptual Foundation of the Universe" (Takeo Yamamoto).
Each conceptual meta-axiom is formalized as a typed structure so that concrete models
and general structural theorems can be machine-checked in Lean 4 + Mathlib.
-/

/-! ## Meta-Axioms (Definitions) -/

/--
**Meta-Axiom 1 & 2: Topological Space, Boundary Conditions, and Action/Loss Functional**
- `Space`: Domain `X` where phenomena occur
- `Boundary`: Boundary subset `∂X` (with `frontier Space` available via topology)
- `Boundary_sub`: `Boundary ⊆ closure Space`
- `L`: Conceptual loss/action functional `L(x)`
-/
structure MetaSystem (α : Type*) [TopologicalSpace α] where
  Space : Set α
  Boundary : Set α
  Boundary_sub : Boundary ⊆ closure Space
  L : α → ℝ

/--
**Meta-Axiom 3: Logical Consistency (`C[F] = 0`)**
A consistency functional `C : α → ℝ` where `C x = 0` characterizes
self-consistent, realizable states.
-/
structure ConsistentMetaSystem (α : Type*) [TopologicalSpace α] extends MetaSystem α where
  C : α → ℝ

/-- The feasible set: points in `Space` satisfying logical consistency `C(x) = 0`. -/
def ConsistentMetaSystem.Feasible {α : Type*} [TopologicalSpace α]
    (S : ConsistentMetaSystem α) : Set α :=
  { x ∈ S.Space | S.C x = 0 }

/--
**Meta-Axiom 1 & Section 3: Constrained Extremum Principle**
`IsConstrainedExtremum S x⋆` formalizes:
`F[x⋆] = Extremum_{x ∈ X} (L(x) | C[x] = 0)`
as global minimization over the logically consistent domain.
-/
def IsConstrainedExtremum {α : Type*} [TopologicalSpace α]
    (S : ConsistentMetaSystem α) (x⋆ : α) : Prop :=
  x⋆ ∈ S.Feasible ∧ ∀ x ∈ S.Feasible, S.L x⋆ ≤ S.L x

/--
**Meta-Axiom 4: Hierarchical Structure**
`F_macro(x) = ∑ i : Fin n, w i * F_micro i x`
Macroscopic functional emerging from weighted micro-functionals.
-/
structure HierarchicalFunctional (α : Type*) (n : ℕ) where
  w : Fin n → ℝ
  F_micro : Fin n → α → ℝ

def HierarchicalFunctional.F_macro {α : Type*} {n : ℕ}
    (H : HierarchicalFunctional α n) (x : α) : ℝ :=
  ∑ i : Fin n, H.w i * H.F_micro i x

/-- Sum of weights of a hierarchical functional. -/
def HierarchicalFunctional.totalWeight {α : Type*} {n : ℕ}
    (H : HierarchicalFunctional α n) : ℝ :=
  ∑ i : Fin n, H.w i

/-- Weight-normalized version of a hierarchical functional. -/
noncomputable def HierarchicalFunctional.normalize {α : Type*} {n : ℕ}
    (H : HierarchicalFunctional α n) : HierarchicalFunctional α n where
  w := fun i => H.w i / H.totalWeight
  F_micro := H.F_micro

/-- Quadratic composition of two consistency functionals: `C₁² + C₂²`. -/
def composeConsistency {α : Type*} (C₁ C₂ : α → ℝ) : α → ℝ :=
  fun x => C₁ x ^ 2 + C₂ x ^ 2

/-! ## Core Theorems Derived from the Meta-Axioms -/

/--
**Theorem 1 (Consistency Filtering / Soundness of Extremum):**
Any realized extremum state automatically lies inside the domain `X`
and satisfies the logical consistency condition `C(x⋆) = 0`.
-/
theorem extremum_implies_consistent {α : Type*} [TopologicalSpace α]
    (S : ConsistentMetaSystem α) {x⋆ : α}
    (h : IsConstrainedExtremum S x⋆) :
    x⋆ ∈ S.Space ∧ S.C x⋆ = 0 :=
  h.1

/--
**Theorem 2 (Value Uniqueness of the Extremum):**
Even if multiple states achieve the extremum, the extremal value `L(x⋆)`
is uniquely determined.
-/
theorem extremum_value_unique {α : Type*} [TopologicalSpace α]
    (S : ConsistentMetaSystem α) {x₁ x₂ : α}
    (h₁ : IsConstrainedExtremum S x₁) (h₂ : IsConstrainedExtremum S x₂) :
    S.L x₁ = S.L x₂ :=
  le_antisymm (h₁.2 x₂ h₂.1) (h₂.2 x₁ h₁.1)

/--
**Theorem 3 (Existence of Realized Extremum via Compactness & Continuity):**
If the logically consistent feasible set is non-empty and compact, and the
action/loss functional `L` is continuous on it, then an extremum `x⋆` exists.
-/
theorem exists_constrained_extremum {α : Type*} [TopologicalSpace α]
    (S : ConsistentMetaSystem α)
    (h_compact : IsCompact S.Feasible)
    (h_nonempty : S.Feasible.Nonempty)
    (h_cont : ContinuousOn S.L S.Feasible) :
    ∃ x⋆, IsConstrainedExtremum S x⋆ := by
  obtain ⟨x⋆, hx⋆_mem, hx⋆_min⟩ := h_compact.exists_isMinOn h_nonempty h_cont
  exact ⟨x⋆, hx⋆_mem, fun x hx => hx⋆_min hx⟩

/--
**Theorem 4 (Hierarchical Superposition & Monotonicity - Axiom 4):**
If all weights `w i ≥ 0` and a state `x⋆` simultaneously minimizes every
micro-functional `F_micro i` on the feasible set, then `x⋆` is automatically
a constrained extremum for the macroscopic functional `F_macro`.
-/
theorem micro_extrema_imply_macro_extremum {α : Type*} [TopologicalSpace α] {n : ℕ}
    (S : ConsistentMetaSystem α)
    (H : HierarchicalFunctional α n)
    (h_nonneg : ∀ i : Fin n, 0 ≤ H.w i)
    (h_macro : S.L = H.F_macro)
    {x⋆ : α}
    (hx⋆_feas : x⋆ ∈ S.Feasible)
    (h_micro : ∀ i : Fin n, ∀ x ∈ S.Feasible, H.F_micro i x⋆ ≤ H.F_micro i x) :
    IsConstrainedExtremum S x⋆ := by
  refine ⟨hx⋆_feas, ?_⟩
  intro x hx
  rw [h_macro]
  unfold HierarchicalFunctional.F_macro
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (h_micro i x hx) (h_nonneg i)

/--
**Theorem 5 (Boundary Trapping under Interior Monotonicity):**
If every interior point has a strictly better feasible neighbor, any constrained
extremum must reside on the topological boundary `frontier S.Space`.
-/
theorem extremum_on_frontier_if_no_interior_min {α : Type*} [TopologicalSpace α]
    (S : ConsistentMetaSystem α) {x⋆ : α}
    (h_ext : IsConstrainedExtremum S x⋆)
    (h_no_int : ∀ x ∈ interior S.Space, ∃ y ∈ S.Feasible, S.L y < S.L x) :
    x⋆ ∈ frontier S.Space := by
  refine ⟨subset_closure h_ext.1.1, ?_⟩
  intro h_int
  obtain ⟨y, hy_feas, hy_lt⟩ := h_no_int x⋆ h_int
  exact not_lt_of_ge (h_ext.2 y hy_feas) hy_lt

/--
**Theorem 5' (Boundary Trapping into Declared `S.Boundary`):**
If `frontier S.Space ⊆ S.Boundary` and no interior point is minimal,
every constrained extremum lies in `S.Boundary`.
-/
theorem extremum_on_boundary {α : Type*} [TopologicalSpace α]
    (S : ConsistentMetaSystem α) {x⋆ : α}
    (h_ext : IsConstrainedExtremum S x⋆)
    (h_no_int : ∀ x ∈ interior S.Space, ∃ y ∈ S.Feasible, S.L y < S.L x)
    (h_sub : frontier S.Space ⊆ S.Boundary) :
    x⋆ ∈ S.Boundary :=
  h_sub (extremum_on_frontier_if_no_interior_min S h_ext h_no_int)

/-! ## Additional Structural Theorems -/

/--
**Theorem 6 (Closedness of the Feasible Set):**
If `Space` is closed and the consistency functional `C` is continuous,
then the feasible set `{ x ∈ Space | C x = 0 }` is closed.
-/
theorem isClosed_feasible {α : Type*} [TopologicalSpace α]
    (S : ConsistentMetaSystem α)
    (h_space : IsClosed S.Space) (h_C : Continuous S.C) :
    IsClosed S.Feasible :=
  h_space.inter (isClosed_singleton.preimage h_C)

/--
**Theorem 6' (Existence from Compact Domain):**
If `Space` is compact and `C` is continuous, then `S.Feasible` is automatically
compact, yielding existence of a constrained extremum.
-/
theorem exists_extremum_of_compact_space {α : Type*} [TopologicalSpace α]
    (S : ConsistentMetaSystem α)
    (h_space : IsCompact S.Space) (h_C : Continuous S.C)
    (h_nonempty : S.Feasible.Nonempty)
    (h_cont : ContinuousOn S.L S.Feasible) :
    ∃ x⋆, IsConstrainedExtremum S x⋆ :=
  exists_constrained_extremum S
    (h_space.inter_right (isClosed_singleton.preimage h_C))
    h_nonempty h_cont

/--
**Theorem 7 (Monotonicity under Tightening Constraints):**
For the same action `L`, tightening the feasible set (`S₁.Feasible ⊆ S₂.Feasible`)
cannot lower the extremal value: `S₂.L x₂ ≤ S₁.L x₁`.
-/
theorem extremum_value_mono_of_feasible_subset {α : Type*} [TopologicalSpace α]
    (S₁ S₂ : ConsistentMetaSystem α)
    (h_L : S₁.L = S₂.L)
    (h_sub : S₁.Feasible ⊆ S₂.Feasible)
    {x₁ x₂ : α}
    (h₁ : IsConstrainedExtremum S₁ x₁)
    (h₂ : IsConstrainedExtremum S₂ x₂) :
    S₂.L x₂ ≤ S₁.L x₁ := by
  rw [h_L]
  exact h₂.2 x₁ (h_sub h₁.1)

/--
**Theorem 8 (Macro Extremum Implies Pareto Optimality):**
If all weights are strictly positive (`w i > 0`), any constrained extremum `x⋆`
of `F_macro` is Pareto optimal on `S.Feasible`: no feasible state can strictly
improve one micro-functional without worsening another.
-/
theorem macro_extremum_implies_pareto_optimal {α : Type*} [TopologicalSpace α] {n : ℕ}
    (S : ConsistentMetaSystem α)
    (H : HierarchicalFunctional α n)
    (h_pos : ∀ i : Fin n, 0 < H.w i)
    (h_macro : S.L = H.F_macro)
    {x⋆ : α}
    (h_ext : IsConstrainedExtremum S x⋆) :
    ¬ ∃ x ∈ S.Feasible,
      (∀ i : Fin n, H.F_micro i x ≤ H.F_micro i x⋆) ∧
      (∃ j : Fin n, H.F_micro j x < H.F_micro j x⋆) := by
  rintro ⟨x, hx_feas, h_le, j, hj_lt⟩
  have h_sum_lt : H.F_macro x < H.F_macro x⋆ := by
    unfold HierarchicalFunctional.F_macro
    exact Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (h_le i) (le_of_lt (h_pos i)))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj_lt (h_pos j)⟩
  have h_sum_ge : H.F_macro x⋆ ≤ H.F_macro x := by
    rw [← h_macro]
    exact h_ext.2 x hx_feas
  exact not_lt_of_ge h_sum_ge h_sum_lt

/--
**Theorem 9 (Scale and Shift Invariance of Extrema):**
Rescaling the action by a positive constant `c > 0` and shifting by `d`
preserves the exact set of constrained extrema.
-/
theorem extremum_iff_pos_affine {α : Type*} [TopologicalSpace α]
    (S S' : ConsistentMetaSystem α)
    (h_feas : S'.Feasible = S.Feasible)
    {c d : ℝ} (hc : 0 < c)
    (h_aff : ∀ x, S'.L x = c * S.L x + d)
    (x⋆ : α) :
    IsConstrainedExtremum S x⋆ ↔ IsConstrainedExtremum S' x⋆ := by
  constructor
  · rintro ⟨hmem, hmin⟩
    refine ⟨by rwa [h_feas], fun x hx => ?_⟩
    rw [h_aff x⋆, h_aff x]
    have hx' : x ∈ S.Feasible := by rwa [← h_feas]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hmin x hx') (le_of_lt hc)) d
  · rintro ⟨hmem, hmin⟩
    refine ⟨by rwa [← h_feas], fun x hx => ?_⟩
    have h := hmin x (by rwa [h_feas])
    rw [h_aff x⋆, h_aff x] at h
    exact le_of_mul_le_mul_left (le_of_add_le_add_right h) hc

/--
**Theorem 10 (Composition of Consistency Constraints):**
Two scalar consistency constraints `C₁(x) = 0` and `C₂(x) = 0` can be combined
into the single constraint `composeConsistency C₁ C₂ x = C₁(x)² + C₂(x)² = 0`.
-/
theorem composeConsistency_eq_zero_iff {α : Type*}
    (C₁ C₂ : α → ℝ) (x : α) :
    composeConsistency C₁ C₂ x = 0 ↔ C₁ x = 0 ∧ C₂ x = 0 := by
  unfold composeConsistency
  constructor
  · intro h
    have ⟨hz1, hz2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg (C₁ x)) (sq_nonneg (C₂ x))).mp h
    exact ⟨sq_eq_zero_iff.mp hz1, sq_eq_zero_iff.mp hz2⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/--
**Theorem 11 (Weight-Normalization Invariance):**
If the total weight `H.totalWeight` is strictly positive, normalizing the weights
by `H.totalWeight` preserves the exact set of constrained extrema.
-/
theorem extremum_iff_normalized_weights {α : Type*} [TopologicalSpace α] {n : ℕ}
    (S S' : ConsistentMetaSystem α)
    (H : HierarchicalFunctional α n)
    (h_feas : S'.Feasible = S.Feasible)
    (h_W : 0 < H.totalWeight)
    (h_L : S.L = H.F_macro)
    (h_L' : S'.L = H.normalize.F_macro)
    (x⋆ : α) :
    IsConstrainedExtremum S x⋆ ↔ IsConstrainedExtremum S' x⋆ := by
  apply extremum_iff_pos_affine S S' h_feas (inv_pos.mpr h_W) (d := 0)
  intro x
  rw [h_L, h_L', add_zero]
  unfold HierarchicalFunctional.F_macro HierarchicalFunctional.normalize
  rw [Finset.mul_sum]
  congr 1
  ext i
  rw [div_eq_inv_mul, mul_assoc]

end YamamotoMetaAxioms
