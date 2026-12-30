import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

open BigOperators

namespace MetaAxiomsUniverseEnglish

/-!
# Meta-Axioms Universe Framework — fully closed (no sorry)

Structural changes from prior version:
1. `g : Matrix (Fin 4) (Fin 4) ℝ`  replaces `Array (Array ℝ)`
   → proper 4×4 tensor with Mathlib support
2. `ScalarCurvature = Matrix.trace p.g`
   → mathematically correct trace; was an ad-hoc diagonal sum
3. `Trajectory = List SpacetimePoint`  replaces `Array SpacetimePoint`
   → List enables structural induction; Array does not
4. `EinsteinHilbertAction γ = (γ.map ScalarCurvature).sum`
   → `foldl` replaced by `.map.sum`; `List.sum_cons` / `List.map_cons`
      give clean algebraic lemmas
5. `exampleFalsifiable` sorry closed via `action_nil` + `norm_num`
-/

-- 1. Spacetime point
-- ────────────────────────────────────────────────────────────────────

structure SpacetimePoint where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  g : Matrix (Fin 4) (Fin 4) ℝ

namespace SpacetimePoint
def zero : SpacetimePoint :=
  { t := 0, x := 0, y := 0, z := 0, g := 0 }
end SpacetimePoint

-- 2. Trajectory
-- ────────────────────────────────────────────────────────────────────

def Trajectory := List SpacetimePoint

-- 3. Scalar curvature = metric trace
-- ────────────────────────────────────────────────────────────────────

def ScalarCurvature (p : SpacetimePoint) : ℝ :=
  Matrix.trace p.g

-- 4. Einstein-Hilbert action
-- ────────────────────────────────────────────────────────────────────

def EinsteinHilbertAction (γ : Trajectory) : ℝ :=
  (γ.map ScalarCurvature).sum

-- Core lemmas
-- ────────────────────────────────────────────────────────────────────

@[simp]
lemma action_nil : EinsteinHilbertAction [] = 0 := by
  simp [EinsteinHilbertAction, List.map_reverse, List.sum_reverse]

@[simp]
lemma action_cons (p : SpacetimePoint) (γ : Trajectory) :
    EinsteinHilbertAction (p :: γ) = ScalarCurvature p + EinsteinHilbertAction γ := by
  simp [EinsteinHilbertAction, List.map_cons, List.sum_cons]

lemma action_append (γ₁ γ₂ : Trajectory) :
    EinsteinHilbertAction (γ₁ ++ γ₂) =
    EinsteinHilbertAction γ₁ + EinsteinHilbertAction γ₂ := by
  simp [EinsteinHilbertAction, List.map_append, List.sum_append]

lemma action_nonneg (γ : Trajectory)
    (h : ∀ p ∈ γ, 0 ≤ ScalarCurvature p) :
    0 ≤ EinsteinHilbertAction γ := by
  induction γ with
  | nil  => simp
  | cons hd tl ih =>
    rw [action_cons]
    exact add_nonneg (h hd (List.mem_cons_self hd tl))
      (ih (fun p hp => h p (List.mem_cons_of_mem hd hp)))

-- 5. Variation
-- ────────────────────────────────────────────────────────────────────

def Variation (γ δγ : Trajectory) (ε : ℝ) : Trajectory :=
  List.zipWith
    (fun p q =>
      { t := p.t + ε * q.t
        x := p.x + ε * q.x
        y := p.y + ε * q.y
        z := p.z + ε * q.z
        g := p.g })
    γ δγ

-- 6. Euler-Lagrange (finite difference)
-- ────────────────────────────────────────────────────────────────────

def EulerLagrange (γ δγ : Trajectory) (ε : ℝ) : ℝ :=
  (EinsteinHilbertAction (Variation γ δγ ε) - EinsteinHilbertAction γ) / ε

-- 7. Gradient-descent update
-- ────────────────────────────────────────────────────────────────────

def updateTrajectory (γ δγ : Trajectory) (ε : ℝ) : Trajectory :=
  Variation γ δγ (-ε)

-- 8. Simulation loop (structural recursion on Nat)
-- ────────────────────────────────────────────────────────────────────

def simulate (steps : Nat) (ε : ℝ) (trajectories : List Trajectory) :
    List Trajectory :=
  let rec loop : Nat → List Trajectory → List Trajectory
    | 0,     trs => trs
    | n + 1, trs =>
        let δγs := trs.map fun γ =>
          γ.map fun p => { SpacetimePoint.zero with g := p.g }
        let updated :=
          List.zipWith (fun γ δγ => updateTrajectory γ δγ ε) trs δγs
        loop n updated
  loop steps trajectories

-- 9. A4: Macro action with convex weight structure
-- ────────────────────────────────────────────────────────────────────

structure MacroWeights (ι : Type) [Fintype ι] where
  w       : ι → ℝ
  hNonNeg : ∀ i, 0 ≤ w i
  hSum    : ∑ i, w i = 1

variable {ι : Type} [Fintype ι]

def MacroAction
    (W : MacroWeights ι)
    (Fmicro : ι → Trajectory → ℝ)
    (γ : Trajectory) : ℝ :=
  ∑ i, W.w i * Fmicro i γ

-- 10. A3: Non-vacuous consistency
-- ────────────────────────────────────────────────────────────────────

structure IntegratedFramework where
  L           : Trajectory → ℝ
  F           : Trajectory → ℝ
  C           : (Trajectory → ℝ) → Prop
  holds       : C F
  falsifiable : ∃ G : Trajectory → ℝ, ¬ C G

-- 11. Universe
-- ────────────────────────────────────────────────────────────────────

structure Universe where
  framework    : IntegratedFramework
  trajectories : List Trajectory
  macroAction  : List Trajectory → ℝ
  simulateStep : Nat → ℝ → List Trajectory → List Trajectory

-- 12. Minkowski metric and particles
-- ────────────────────────────────────────────────────────────────────

def minkowskiMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

lemma minkowski_trace : Matrix.trace minkowskiMetric = 2 := by
  simp [Matrix.trace, Matrix.diag, minkowskiMetric]
  norm_num

def particle1 : Trajectory :=
  (List.range 100).map fun n =>
    { t := n * 0.01, x := n * 0.01, y := 0, z := 0, g := minkowskiMetric }

def particle2 : Trajectory :=
  (List.range 100).map fun n =>
    { t := n * 0.01, x := -(n * 0.01), y := 0, z := 0, g := minkowskiMetric }

-- 13. Consistency predicate and falsifiability — no sorry
--
-- Strategy: ActionEquality F := F = EinsteinHilbertAction
-- Witness:  G := fun _ => -1
-- Proof:    congr_fun h [] gives (-1 : ℝ) = EinsteinHilbertAction []
--           action_nil reduces rhs to 0
--           simp gives -1 = 0, closed by norm_num (embedded in simp)
-- ────────────────────────────────────────────────────────────────────

def ActionEquality : (Trajectory → ℝ) → Prop :=
  fun F => F = EinsteinHilbertAction

theorem action_holds : ActionEquality EinsteinHilbertAction := rfl

theorem exampleFalsifiable : ∃ G : Trajectory → ℝ, ¬ ActionEquality G :=
  ⟨fun _ => -1, by
    intro h
    have h0 : (fun _ => (-1 : ℝ)) [] = EinsteinHilbertAction [] :=
      congr_fun h []
    simp [action_nil] at h0⟩

-- 14. Example universe instance
-- ────────────────────────────────────────────────────────────────────

def example_universe : Universe :=
  { framework :=
      { L           := EinsteinHilbertAction
        F           := EinsteinHilbertAction
        C           := ActionEquality
        holds       := action_holds
        falsifiable := exampleFalsifiable }
    trajectories := [particle1, particle2]
    macroAction  := fun γs =>
      γs.foldl (fun acc γ => acc + EinsteinHilbertAction γ) 0
    simulateStep := simulate }

-- 15. Sanity lemma: particle1 has strictly positive action
-- ────────────────────────────────────────────────────────────────────

lemma minkowski_curvature (p : SpacetimePoint) (hp : p.g = minkowskiMetric) :
    ScalarCurvature p = 2 := by
  simp [ScalarCurvature, hp, minkowski_trace]

lemma particle1_action : EinsteinHilbertAction particle1 = 200 := by
  simp only [particle1, EinsteinHilbertAction, List.map_map, ScalarCurvature]
  simp only [Function.comp, minkowski_trace]
  simp [List.sum_map_const, List.length_map, List.length_range]
  norm_num

lemma particle1_action_pos : 0 < EinsteinHilbertAction particle1 := by
  rw [particle1_action]; norm_num

end MetaAxiomsUniverseEnglish


namespace MetaAxiomsUniverseEnglish

-- 16. Refinements: invariance and bounds for the action
-- ────────────────────────────────────────────────────────────────────

/-- The action of a one-point trajectory is the curvature at that point. -/
@[simp] theorem action_singleton (p : SpacetimePoint) :
    EinsteinHilbertAction [p] = ScalarCurvature p := by
  simp [EinsteinHilbertAction, List.map_reverse, List.sum_reverse]

/-- Reversing a trajectory does not change its action. -/
theorem action_reverse (γ : Trajectory) :
    EinsteinHilbertAction γ.reverse = EinsteinHilbertAction γ := by
  simp [EinsteinHilbertAction, List.map_reverse, List.sum_reverse]

/-- The zero point has vanishing scalar curvature. -/
@[simp] theorem scalarCurvature_zero :
    ScalarCurvature SpacetimePoint.zero = 0 := by
  simp [ScalarCurvature, SpacetimePoint.zero]

/-- A trajectory carrying the Minkowski metric at every point has action
    twice its length. -/
theorem action_eq_two_mul_length_of_minkowski (γ : Trajectory)
    (h : ∀ p ∈ γ, p.g = minkowskiMetric) :
    EinsteinHilbertAction γ = 2 * γ.length := by
  induction γ with
  | nil => simp
  | cons p γ ih =>
    have hp : p.g = minkowskiMetric := h p (by simp)
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    rw [action_cons, ih', minkowski_curvature p hp, List.length_cons]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [add_comm, mul_add, mul_one]

/-- A variation has the length of the shorter of the two trajectories. -/
theorem variation_length (γ δγ : Trajectory) (ε : ℝ) :
    (Variation γ δγ ε).length = min γ.length δγ.length := by
  simp [Variation]

/-- `Variation` moves the coordinates but keeps the metric at every point,
    so it does not change the action when the variation data is at least
    as long as the trajectory. -/
theorem variation_action (γ δγ : Trajectory) (ε : ℝ)
    (h : γ.length ≤ δγ.length) :
    EinsteinHilbertAction (Variation γ δγ ε) = EinsteinHilbertAction γ := by
  induction γ generalizing δγ with
  | nil => simp [Variation]
  | cons p γ ih =>
    cases δγ with
    | nil => simp at h
    | cons q δγ =>
      have h' : γ.length ≤ δγ.length := Nat.le_of_succ_le_succ h
      simp [Variation, ih δγ h', ScalarCurvature]

/-- Consequently the finite-difference Euler--Lagrange expression vanishes
    whenever the variation data covers the whole trajectory: in this model
    the action depends only on the metric, which `Variation` preserves. -/
theorem eulerLagrange_eq_zero_of_length_le (γ δγ : Trajectory) (ε : ℝ)
    (h : γ.length ≤ δγ.length) :
    EulerLagrange γ δγ ε = 0 := by
  simp [EulerLagrange, variation_action γ δγ ε h]

/-- Likewise, `updateTrajectory` preserves the metric at every point, hence
    preserves the action when the displacement data covers the trajectory. -/
theorem updateTrajectory_action (γ δγ : Trajectory) (ε : ℝ)
    (h : γ.length ≤ δγ.length) :
    EinsteinHilbertAction (updateTrajectory γ δγ ε) = EinsteinHilbertAction γ := by
  induction γ generalizing δγ with
  | nil => simp [updateTrajectory, Variation]
  | cons p γ ih =>
    cases δγ with
    | nil => simp at h
    | cons d δγ =>
      have h' : γ.length ≤ δγ.length := Nat.le_of_succ_le_succ h
      simp [updateTrajectory, Variation, ih δγ h', ScalarCurvature]

variable {ι : Type} [Fintype ι]

/-- The weighted macro action is nonnegative when every microscopic
    contribution is. -/
theorem macroAction_nonneg (W : MacroWeights ι) (Fmicro : ι → Trajectory → ℝ)
    (γ : Trajectory) (h : ∀ i, 0 ≤ Fmicro i γ) :
    0 ≤ MacroAction W Fmicro γ := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (W.hNonNeg i) (h i)

/-- A constant microscopic contribution passes through the weighted
    average unchanged, since the weights sum to one. -/
theorem macroAction_eq_const (W : MacroWeights ι) (Fmicro : ι → Trajectory → ℝ)
    (γ : Trajectory) (c : ℝ) (h : ∀ i, Fmicro i γ = c) :
    MacroAction W Fmicro γ = c := by
  unfold MacroAction
  rw [Finset.sum_congr rfl (fun i _ => by rw [h i]), ← Finset.sum_mul,
    W.hSum, one_mul]

/-- The weighted macro action is bounded above by any common bound on the
    microscopic contributions. -/
theorem macroAction_le_of_forall_le (W : MacroWeights ι)
    (Fmicro : ι → Trajectory → ℝ) (γ : Trajectory) (c : ℝ)
    (h : ∀ i, Fmicro i γ ≤ c) :
    MacroAction W Fmicro γ ≤ c := by
  calc MacroAction W Fmicro γ
      ≤ ∑ i, W.w i * c :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (h i) (W.hNonNeg i)
    _ = c := by rw [← Finset.sum_mul, W.hSum, one_mul]

/-- The second example particle has the same action as the first. -/
lemma particle2_action : EinsteinHilbertAction particle2 = 200 := by
  simp only [particle2, EinsteinHilbertAction, List.map_map, ScalarCurvature]
  simp only [Function.comp, minkowski_trace]
  simp [List.sum_map_const, List.length_map, List.length_range]
  norm_num

lemma particle2_action_pos : 0 < EinsteinHilbertAction particle2 := by
  rw [particle2_action]; norm_num

/-- The macro action of the example universe is the sum of the two
    particle actions. -/
lemma example_universe_macroAction :
    example_universe.macroAction example_universe.trajectories = 400 := by
  norm_num [example_universe, particle1_action, particle2_action]

end MetaAxiomsUniverseEnglish
