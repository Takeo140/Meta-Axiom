/-
License: Apache-2.0
Author: Takeo Yamamoto
-/
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.Tactic

open BigOperators

namespace MetaAxioms

-- ─────────────────────────────────────────────────
-- 元の枠組み定義（ご提示コードの骨格）
-- ─────────────────────────────────────────────────
def IsMinimal {X : Type} (L : X → ℝ) (x₀ : X) : Prop :=
  ∀ x, L x₀ ≤ L x

structure TopologicalMinimum (X : Type) [TopologicalSpace X] where
  L  : X → ℝ
  x₀ : X
  hL : Continuous L
  hMin : IsMinimal L x₀

structure IsConsistent {X : Type}
    (C : (X → ℝ) → Prop)
    (F : X → ℝ) : Prop where
  holds       : C F
  falsifiable : ∃ G : X → ℝ, ¬ C G

structure HierarchicalMacro (X : Type) {ι : Type} [Fintype ι] where
  w       : ι → ℝ
  Fmicro  : ι → X → ℝ
  hNonNeg : ∀ i, 0 ≤ w i
  hSum    : ∑ i, w i = 1

def MacroFunction {ι : Type} [Fintype ι] {X : Type}
    (H : HierarchicalMacro X (ι := ι)) : X → ℝ :=
  fun x => ∑ i, H.w i * H.Fmicro i x

structure IntegratedFramework (X : Type) [TopologicalSpace X]
    (ι : Type) [Fintype ι] where
  tm : TopologicalMinimum X
  C  : (X → ℝ) → Prop
  F  : X → ℝ
  hC : IsConsistent C F
  H  : HierarchicalMacro X (ι := ι)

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

lemma macro_continuous {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X]
    (H : HierarchicalMacro X (ι := ι))
    (hCont : ∀ i, Continuous (H.Fmicro i)) :
    Continuous (MacroFunction H) := by
  unfold MacroFunction
  exact continuous_finset_sum Finset.univ (fun i _ => Continuous.const_smul (hCont i) (H.w i))

lemma macro_lower_bound {ι : Type} [Fintype ι] {X : Type}
    (H : HierarchicalMacro X (ι := ι))
    (m : ℝ)
    (hBound : ∀ i x, m ≤ H.Fmicro i x)
    (x : X) :
    m ≤ MacroFunction H x := by
  unfold MacroFunction
  have h_eq : ∑ i : ι, H.w i * m = m := by
    rw [← Finset.sum_mul, H.hSum, mul_one]
  rw [← h_eq]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hBound i x) (H.hNonNeg i)

lemma framework_consistency_preserved {X : Type} [TopologicalSpace X]
    {ι : Type} [Fintype ι]
    (M : IntegratedFramework X ι) :
    ∃ G, ¬ M.C G := M.hC.falsifiable

lemma realization_implies_predicate {X : Type} [TopologicalSpace X]
    {ι : Type} [Fintype ι]
    (M : IntegratedFramework X ι)
    (x₀ : X) (_hR : IsRealization M x₀) :
    M.C M.F :=
  M.hC.holds

-- ─────────────────────────────────────────────────
-- 連鎖導出定理群（Derivation Chain）
-- ─────────────────────────────────────────────────

/-- 定理 5（上界伝播）：
    全ミクロ関数が定数 `u` で上から抑えられるとき、凸結合である `MacroFunction H` も `u` 以下になる。 -/
theorem macro_upper_bound {ι : Type} [Fintype ι] {X : Type}
    (H : HierarchicalMacro X (ι := ι))
    (u : ℝ)
    (hBound : ∀ i x, H.Fmicro i x ≤ u)
    (x : X) :
    MacroFunction H x ≤ u := by
  unfold MacroFunction
  have h_eq : ∑ i : ι, H.w i * u = u := by
    rw [← Finset.sum_mul, H.hSum, mul_one]
  rw [← h_eq]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (hBound i x) (H.hNonNeg i)

/-- 定理 6（区間保存／挟み撃ち）：
    `macro_lower_bound` と `macro_upper_bound` を組み合わせ、全ミクロ関数が `[m, u]` に
    収まるならば、マクロ関数も同じ区間 `[m, u]` に収まる。 -/
theorem macro_in_interval {ι : Type} [Fintype ι] {X : Type}
    (H : HierarchicalMacro X (ι := ι))
    (m u : ℝ)
    (hLo : ∀ i x, m ≤ H.Fmicro i x)
    (hHi : ∀ i x, H.Fmicro i x ≤ u)
    (x : X) :
    m ≤ MacroFunction H x ∧ MacroFunction H x ≤ u :=
  ⟨macro_lower_bound H m hLo x, macro_upper_bound H u hHi x⟩

/-- 定理 7（定数ミクロ関数の固定性）：
    すべてのミクロ関数が同一の定数 `c` を返すとき、`MacroFunction H x = c` となる。
    （`macro_lower_bound` と `macro_upper_bound` からの直接導出） -/
theorem macro_const_eq {ι : Type} [Fintype ι] {X : Type}
    (H : HierarchicalMacro X (ι := ι))
    (c : ℝ)
    (hConst : ∀ i x, H.Fmicro i x = c)
    (x : X) :
    MacroFunction H x = c := by
  have hLo : ∀ i x, c ≤ H.Fmicro i x := fun i y => le_of_eq (hConst i y).symm
  have hHi : ∀ i x, H.Fmicro i x ≤ c := fun i y => le_of_eq (hConst i y)
  exact le_antisymm (macro_upper_bound H c hHi x) (macro_lower_bound H c hLo x)

/-- 定理 8（マクロ関数単調性保存）：
    全ミクロ関数が単調非減少（`Monotone`）ならば、`MacroFunction H` も単調非減少になる。 -/
theorem macro_monotone {ι : Type} [Fintype ι] {X : Type} [Preorder X]
    (H : HierarchicalMacro X (ι := ι))
    (hMono : ∀ i, Monotone (H.Fmicro i)) :
    Monotone (MacroFunction H) := by
  intro a b hab
  unfold MacroFunction
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hMono i hab) (H.hNonNeg i)

/-- 定理 9（極小点の値の一致）：
    `x₁` と `x₂` がともに `L` の大域的極小点（`IsMinimal`）ならば、`L x₁ = L x₂` である。 -/
theorem minimal_values_eq {X : Type} {L : X → ℝ} {x₁ x₂ : X}
    (h₁ : IsMinimal L x₁) (h₂ : IsMinimal L x₂) :
    L x₁ = L x₂ :=
  le_antisymm (h₁ x₂) (h₂ x₁)

/-- 定理 10（実現点における大域極小値の不変性）：
    フレームワーク `M` の実現点 `x₀` における `M.tm.L x₀` は、
    基準点 `M.tm.x₀` における値と等しく、かつ任意の `x` に対して `M.tm.L x₀ ≤ M.tm.L x`。 -/
theorem realization_value_and_bound {X : Type} [TopologicalSpace X]
    {ι : Type} [Fintype ι]
    (M : IntegratedFramework X ι)
    (x₀ : X)
    (hR : IsRealization M x₀) :
    M.tm.L x₀ = M.tm.L M.tm.x₀ ∧ ∀ x, M.tm.L x₀ ≤ M.tm.L x := by
  constructor
  · rw [← hR]
  · exact realization_is_minimal M x₀ hR

/-- 定理 11（マクロ関数の位相的極小化構造への昇格）：
    各ミクロ関数が連続であり、かつ `MacroFunction H` が点 `x_min` で最小値をとるならば、
    `MacroFunction H` を `L` とする `TopologicalMinimum X` を構成できる。 -/
def macroToTopologicalMinimum {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X]
    (H : HierarchicalMacro X (ι := ι))
    (hCont : ∀ i, Continuous (H.Fmicro i))
    (x_min : X)
    (hMinMacro : IsMinimal (MacroFunction H) x_min) :
    TopologicalMinimum X where
  L    := MacroFunction H
  x₀   := x_min
  hL   := macro_continuous H hCont
  hMin := hMinMacro

/-- 定理 12（A3 整合性の反例存在と充足の両立）：
    `IntegratedFramework` を満たす系では、`C F` が成り立つ一方で `C` を破る関数 `G` が
    必ず存在し、さらに `F` と `G` は互いに異なる関数（`F ≠ G`）であることが従う。 -/
theorem framework_has_counterexample_distinct_from_F {X : Type} [TopologicalSpace X]
    {ι : Type} [Fintype ι]
    (M : IntegratedFramework X ι) :
    ∃ G : X → ℝ, ¬ M.C G ∧ M.F ≠ G := by
  obtain ⟨G, hNotCG⟩ := framework_consistency_preserved M
  refine ⟨G, hNotCG, ?_⟩
  intro hEq
  have hCF : M.C M.F := M.hC.holds
  rw [hEq] at hCF
  exact hNotCG hCF

/-- 定理 13（連続写像の引き戻しによる位相的極小点の保存）：
    `tm : TopologicalMinimum X` と連続写像 `φ : Y → X` があるとき、
    `φ y₀ = tm.x₀` となる `y₀ : Y` が存在すれば、`L ∘ φ` も `Continuous` であり、
    `y₀` で大域的極小値（`IsMinimal (tm.L ∘ φ) y₀`）をとる。 -/
theorem pullback_topological_minimum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (tm : TopologicalMinimum X)
    (φ : Y → X)
    (hφ_cont : Continuous φ)
    (y₀ : Y)
    (hy₀ : φ y₀ = tm.x₀) :
    Continuous (fun y => tm.L (φ y)) ∧ IsMinimal (fun y => tm.L (φ y)) y₀ := by
  refine ⟨tm.hL.comp hφ_cont, ?_⟩
  intro y
  rw [hy₀]
  exact tm.hMin (φ y)

end MetaAxioms
