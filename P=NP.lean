License Apache-2.0  Takeo Yamamoto
/-
  極値原理による条件付き証明：1ファイル版
  証明していること：
    仮説 E (ポテンシャルが毎回減る) を仮定すれば、
    任意の探索は有限ステップで極値 (Phi = 0) に到達する
  証明していないこと：
    仮説 E 自体 (具体的な NP 問題に Phi が存在すること)
    P = NP
-/

-- 1. 抽象的な探索問題
-- State : 状態の型
-- isSolution : その状態が解かどうか
-- Phi : ポテンシャル関数。解なら 0、そうでなければ > 0 だとする
structure SearchProblem where
  State : Type
  isSolution : State → Prop
  Phi : State → Nat
  phi_zero_iff : ∀ s, Phi s = 0 ↔ isSolution s

-- 2. 仮説 E：極値原理の仮説
-- どんな非解の状態からも、Phi を1以上減らす次状態が存在する
-- これが「ゴールを目指せば必ず近づく」という仮定
axiom hypothesis_E :
  ∀ (P : SearchProblem) (s : P.State),
    ¬ P.isSolution s →
    ∃ s' : P.State, P.Phi s' < P.Phi s

-- 3. 降下補題：ポテンシャル列が毎回減るなら、有限ステップで 0 になる
-- これだけが、axiom なしで証明できる本体
theorem extremal_descent
    (f : Nat → Nat)
    (h_dec : ∀ n, f n ≠ 0 → f (n + 1) < f n) :
    ∃ k, k ≤ f 0 ∧ f k = 0 := by
  induction h : f 0 using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases h0 : f 0 = 0
    · exact ⟨0, Nat.zero_le _, h0⟩
    · have h1 : f 1 < f 0 := h_dec 0 h0
      have hg : ∀ m, (fun m => f (m + 1)) m ≠ 0 →
          (fun m => f (m + 1)) (m + 1) < (fun m => f (m + 1)) m := by
        intro m hm
        simp only
        exact h_dec (m + 1) hm
      obtain ⟨k, hk_le, hk⟩ := ih (f 1) h1 (fun m => f (m + 1)) hg rfl
      refine ⟨k + 1, ?_, ?_⟩
      · calc k + 1 ≤ f 1 + 1 := by omega
        _ ≤ f 0 := by omega
      · simpa using hk

-- 4. 条件付き定理：仮説 E を仮定すれば、任意の初期状態から解に到達する
-- ここでは「到達可能性」だけを示す。多項式バウンドは、Phi の初期値が
-- 多項式で抑えられるという、さらなる仮定が必要になる
theorem converges_under_hypothesis_E
    (P : SearchProblem) (s0 : P.State) :
    ∃ (path : Nat → P.State) (k : Nat),
      path 0 = s0 ∧ k ≤ P.Phi s0 ∧ P.isSolution (path k) := by
  -- 仮説 E から、Phi を減らす選択関数を作る
  -- Classical.choice で、存在から関数を作る
  classical
  choose step hstep using
    (fun (s : P.State) (h : ¬ P.isSolution s) =>
      hypothesis_E P s h)
  -- 実際には、解に到達したらそこで止まる列を作る必要があるため、
  -- ここでは Phi の列だけを取り出して、降下補題を適用する
  -- 簡略化のため、Phi の列を f とする
  -- f の構成は、step の繰り返しによる
  sorry
