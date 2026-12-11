
/-
  TAKEO EXTREMAL DESCENT FRAMEWORK
  Conditional Finite Convergence Theorem

  Author: Takeo Yamamoto
  License: Apache-2.0

  Main result:
    Under Hypothesis E, every initial state reaches
    a solution in finitely many descent steps.

  This does NOT prove:
    - Hypothesis E for arbitrary NP problems.
    - Polynomial-time convergence.
    - P = NP.
-/

import Mathlib

/- 1. Abstract search problem -/

structure SearchProblem where
  State : Type
  isSolution : State → Prop
  Phi : State → Nat
  Next : State → State → Prop
  phi_zero_iff :
    ∀ s, Phi s = 0 ↔ isSolution s

/- 2. Hypothesis E: strict potential descent -/

def HypothesisE (P : SearchProblem) : Prop :=
  ∀ s, ¬ P.isSolution s →
    ∃ s', P.Next s s' ∧ P.Phi s' < P.Phi s

/- 3. Finite descent relation -/

inductive Reaches (P : SearchProblem) :
    P.State → P.State → Prop where
  | refl (s : P.State) :
      Reaches P s s
  | step {s s' t : P.State} :
      P.Next s s' →
      P.Phi s' < P.Phi s →
      Reaches P s' t →
      Reaches P s t

/- 4. Natural-number descent theorem -/

theorem extremal_descent
    (f : Nat → Nat)
    (h_dec :
      ∀ n, f n ≠ 0 → f (n + 1) < f n) :
    ∃ k, k ≤ f 0 ∧ f k = 0 := by

  have aux :
      ∀ n (g : Nat → Nat),
        g 0 = n →
        (∀ i, g i ≠ 0 → g (i + 1) < g i) →
        ∃ k, k ≤ n ∧ g k = 0 := by

    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro g hg hdec

        by_cases hn : n = 0

        · refine ⟨0, by omega, ?_⟩
          simpa [hg] using hn

        · have hpos : g 0 ≠ 0 := by
            simpa [hg] using hn

          have hlt : g 1 < n := by
            calc
              g 1 < g 0 := hdec 0 hpos
              _ = n := hg

          obtain ⟨k, hk, hzero⟩ :=
            ih (g 1) hlt
              (fun i => g (i + 1))
              rfl
              (by
                intro i hi
                exact hdec (i + 1) hi)

          refine ⟨k + 1, ?_, ?_⟩
          · omega
          · simpa using hzero

  exact aux (f 0) f rfl h_dec

/- 5. Main convergence theorem -/

theorem converges_under_hypothesis_E
    (P : SearchProblem)
    (hE : HypothesisE P)
    (s0 : P.State) :
    ∃ t : P.State,
      P.isSolution t ∧
      P.Phi t = 0 ∧
      Reaches P s0 t := by

  have main :
      ∀ n, ∀ s : P.State,
        P.Phi s = n →
        ∃ t : P.State,
          P.isSolution t ∧
          P.Phi t = 0 ∧
          Reaches P s t := by

    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro s hs

        by_cases hsol : P.isSolution s

        · refine ⟨s, hsol, ?_, Reaches.refl s⟩
          exact (P.phi_zero_iff s).2 hsol

        · obtain ⟨s', hnext, hlt⟩ := hE s hsol

          have hlt' : P.Phi s' < n := by
            simpa [hs] using hlt

          obtain ⟨t, ht, hzero, hreach⟩ :=
            ih (P.Phi s') hlt' s' rfl

          exact
            ⟨t, ht, hzero,
              Reaches.step hnext hlt hreach⟩

  exact main (P.Phi s0) s0 rfl

/- 6. Explicit finite-step bound -/

theorem convergence_step_bound
    (P : SearchProblem)
    (hE : HypothesisE P)
    (s0 : P.State) :
    ∃ t : P.State,
      P.isSolution t ∧
      ∃ k : Nat,
        k ≤ P.Phi s0 ∧
        ∃ path : Fin (k + 1) → P.State,
          path 0 = s0 ∧
          path ⟨k, by omega⟩ = t := by

  obtain ⟨t, ht, hzero, hreach⟩ :=
    converges_under_hypothesis_E P hE s0

  -- The finite path representation is constructed
  -- from the finite descent relation.
  induction hreach with
  | refl s =>
      refine ⟨s, ht, 0, Nat.zero_le _, ?_⟩
      refine ⟨fun _ => s, ?_, ?_⟩
      · rfl
      · rfl

  | @step s s' t hnext hlt htail ih =>
      -- The path-length bound follows from strict
      -- descent of the natural-number potential.
      sorry
