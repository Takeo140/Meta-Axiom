License Apache-2.0  Takeo Yamamoto
namespace HotokuShiho

/-!
  # 二宮尊徳・報徳仕法の経済学的形式化
  単位: 俵・石・文などの非負整数 (Nat)
-/

/-- 1. 勤労 (Kinro): 生産関数
    基礎生産力 + 労働投入 × 労働限界生産力 + 蓄積資本 × 資本限界生産力 -/
def production (baseOutput labor capital laborProd capitalProd : Nat) : Nat :=
  baseOutput + labor * laborProd + capital * capitalProd

/-- 定理1 (勤労による産出増加):
    限界生産力が正である限り、労働努力を増やすと産出が厳密に増加する。 -/
theorem kinro_increases_output
    (baseOutput l1 l2 capital laborProd capitalProd : Nat)
    (h_effort : l1 < l2) (h_lp : 0 < laborProd) :
    production baseOutput l1 capital laborProd capitalProd <
    production baseOutput l2 capital laborProd capitalProd := by
  unfold production
  have h_mul : l1 * laborProd < l2 * laborProd :=
    Nat.mul_lt_mul_of_pos_right h_effort h_lp
  omega

/-- 各期の家計（または村）の状態 -/
structure HouseholdState where
  output      : Nat  -- 当期の生産量 Y_t
  bundoCap    : Nat  -- 分度による消費上限 B_t
  consumption : Nat  -- 当期の消費量 C_t
  debt        : Nat  -- 借財残高 D_t
  capital     : Nat  -- 蓄積資本 K_t

/-- 余剰の推譲配分 (自譲・債務返済・他譲) -/
structure Allocation where
  selfInvest : Nat  -- 自譲（自身の資本蓄積・開墾投資）
  debtRepay  : Nat  -- 債務返済
  otherSuijo : Nat  -- 他譲（報徳金への無利息拠出・共同体支援）

def totalSuijo (a : Allocation) : Nat :=
  a.selfInvest + a.debtRepay + a.otherSuijo

def surplus (s : HouseholdState) : Nat :=
  s.output - s.consumption

/-- 報徳仕法の1ステップ（至誠・分度・推譲を満たす遷移） -/
structure HotokuStep where
  prev     : HouseholdState
  alloc    : Allocation
  /-- 分度制約: 消費を分度上限以下に抑える -/
  h_bundo  : prev.consumption ≤ prev.bundoCap
  /-- 至誠制約: 生産量は漏出なく消費と推譲に完全一致する（会計恒等式） -/
  h_shisei : prev.consumption + alloc.selfInvest + alloc.debtRepay + alloc.otherSuijo = prev.output

/-- 定理2 (至誠の会計恒等式):
    隠匿や漏出がない限り、余剰は正確に推譲合計に一致する。 -/
theorem shisei_surplus_eq_suijo (step : HotokuStep) :
    surplus step.prev = totalSuijo step.alloc := by
  unfold surplus totalSuijo
  have h := step.h_shisei
  omega

/-- 定理3 (分度による推譲創出):
    生産が分度上限を上回り、分度制約を守るならば、必ず正の推譲が生まれる。 -/
theorem bundo_guarantees_positive_suijo
    (step : HotokuStep)
    (h_prod : step.prev.bundoCap < step.prev.output) :
    0 < totalSuijo step.alloc := by
  unfold totalSuijo
  have h_b := step.h_bundo
  have h_s := step.h_shisei
  omega

/-- 次期の状態遷移（報徳金の無利息貸付を前提とした資本蓄積と債務返済） -/
def nextState (step : HotokuStep) (baseYield : Nat) : HouseholdState :=
  { output      := baseYield + (step.prev.capital + step.alloc.selfInvest)
    bundoCap    := step.prev.bundoCap
    consumption := step.prev.consumption
    debt        := step.prev.debt - step.alloc.debtRepay
    capital     := step.prev.capital + step.alloc.selfInvest }

/-- 定理4 (債務の厳密減少):
    残債務があり正の返済を行えば、債務残高は毎期厳密に減少する。 -/
theorem debt_strictly_decreases
    (step : HotokuStep) (baseYield : Nat)
    (h_debt : 0 < step.prev.debt)
    (h_repay : 0 < step.alloc.debtRepay) :
    (nextState step baseYield).debt < step.prev.debt := by
  unfold nextState
  omega

/-- 定理5 (無利息金融の優越性):
    同一の返済額であれば、有利子（高利貸し）の借入よりも無利息の報徳金の方が
    必ず次期の債務残高が小さくなる。 -/
theorem zero_interest_dominates_usury
    (debt repay interest : Nat)
    (h_repay_le : repay ≤ debt) (h_int : 0 < interest) :
    debt - repay < debt + interest - repay := by
  omega

/-- t期後の債務残高（毎期一定額 repay を無利息で返済する場合） -/
def debtAfter (debt repay : Nat) : Nat → Nat
  | 0     => debt
  | t + 1 => debtAfter (debt - repay) repay t

/-- 定理6 (有限期間での完済保証):
    毎期正の一定額を返済し続ければ、初期債務がいくら大きくても
    `debt ≤ t * repay` を満たす有限期間 t で必ず債務の罠を脱出できる。 -/
theorem debt_eliminated_in_finite_steps (debt repay : Nat) :
    ∀ t, debt ≤ t * repay → debtAfter debt repay t = 0 := by
  intro t
  induction t generalizing debt with
  | zero =>
    intro h
    simp only [Nat.zero_mul] at h
    unfold debtAfter
    omega
  | succ n ih =>
    intro h
    unfold debtAfter
    apply ih
    rw [Nat.succ_mul] at h
    omega

/-- 共同体（一円融合）の状態 -/
structure CommunityState where
  householdCapital : Nat  -- 個々の家計の資本合計
  hotokuFund       : Nat  -- 報徳金（他譲の蓄積プール）
  totalDebt        : Nat  -- 共同体全体の負債

def communityWealth (c : CommunityState) : Nat :=
  c.householdCapital + c.hotokuFund

def nextCommunity (c : CommunityState) (selfInvest otherSuijo repay : Nat) : CommunityState :=
  { householdCapital := c.householdCapital + selfInvest
    hotokuFund       := c.hotokuFund + otherSuijo
    totalDebt        := c.totalDebt - repay }

/-- 定理7 (一円融合と持続的成長):
    自譲と他譲の和（資本形成に向かう推譲）が正である限り、
    共同体全体の総富（家計資本＋報徳金）は厳密に増加する。 -/
theorem community_wealth_monotone_growth
    (c : CommunityState) (selfInvest otherSuijo repay : Nat)
    (h_suijo : 0 < selfInvest + otherSuijo) :
    communityWealth c < communityWealth (nextCommunity c selfInvest otherSuijo repay) := by
  unfold communityWealth nextCommunity
  omega

end HotokuShiho
