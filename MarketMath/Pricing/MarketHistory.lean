import MarketMath.Core.Market
import MarketMath.Pricing.Binomial
import MarketMath.Pricing.Ledger

/-! # Replication inside a market history

The hedger `H` and the dealer `D` are holders of the universal market. `x` is the
instrument and `c` the money asset. A history of the market *realises* the hedge along a
price history when, at every node,

* **dealer property:** the hedger's units move to the target holding by one universal
  trade with the dealer at the node's quoted price, or no trade is needed;
* **interest property:** the hedger's money then receives the external interest flow;
* **grid property:** the next quoted price is the current one times `u` or `d`
  (`Grid.price`).

Each of these is a property of the market history itself: every trade and flow is an
actual universal step. Results:

* `realised_marked_wealth`: the hedger's ledger, marked at the quoted price, equals the
  self-financing wealth of `Binomial` at every node;
* `market_replication`: if the market realises the hedge, then after `n` periods the
  hedger's marked holdings equal the payoff on **every** path;
* `market_unique_price`: if the market realises some strategy along every path of length
  `n`, and the final marked holdings always equal the payoff, the hedger started with
  exactly the CRR value.
-/

namespace MarketMath.Pricing.MarketHistory

open MarketMath.Core MarketMath.Pricing.Binomial MarketMath.Pricing.Ledger

variable {Id Holder Asset : Type*} [DecidableEq Id] [DecidableEq Asset]

abbrev MState (Id Holder Asset : Type*) := State Id Holder Asset ℝ

/-- One rebalance at price `p` towards the holding `target`: either the hedger already
holds `target` and nothing happens, or one universal trade between hedger and dealer in
`(x, c)` at price `p` moves it there. -/
def Rebalance (H D : Holder) (x c : Asset) (p target : ℝ) (state next : MState Id Holder Asset) : Prop :=
  (holding state.ledger H x = target ∧ next = state) ∨
    ∃ buyer seller q, state.Step (.trade buyer seller p q) next ∧
      (state.order buyer).instrument = x ∧ (state.order buyer).quote = c ∧
      (((state.order buyer).owner = H ∧ (state.order seller).owner = D ∧
          holding state.ledger H x + q = target) ∨
        ((state.order buyer).owner = D ∧ (state.order seller).owner = H ∧
          holding state.ledger H x - q = target))

/-- The market realises the strategy `Δ` from initial money `W₀` along a price history. -/
inductive Realises (g : Grid) (S₀ W₀ : ℝ) (Δ : List Bool → ℝ) (H D : Holder) (x c : Asset) :
    List Bool → MState Id Holder Asset → Prop
  | start {state : MState Id Holder Asset} (units : holding state.ledger H x = 0)
      (money : holding state.ledger H c = W₀) : Realises g S₀ W₀ Δ H D x c [] state
  | round {history : List Bool} {state mid next : MState Id Holder Asset} (move : Bool)
      (prev : Realises g S₀ W₀ Δ H D x c history state)
      (rebalance : Rebalance H D x c (g.price S₀ history) (Δ history) state mid)
      (interest : mid.Step (.flow (MarketMath.Pricing.Ledger.interest mid.ledger H c g.R)) next) :
      Realises g S₀ W₀ Δ H D x c (move :: history) next

/-- Marked wealth of the hedger at price `p`. -/
def marked (ledger : Positions Holder Asset ℝ) (H : Holder) (x c : Asset) (p : ℝ) : ℝ :=
  holding ledger H x * p + holding ledger H c

/-- A rebalance sets the units to the target and keeps marked wealth at the trade price. -/
theorem rebalance_effect {H D : Holder} {x c : Asset} {p target : ℝ}
    {state next : MState Id Holder Asset} (distinct : H ≠ D) (assets : x ≠ c)
    (rebalance : Rebalance H D x c p target state next) :
    holding next.ledger H x = target ∧ marked next.ledger H x c p = marked state.ledger H x c p := by
  rcases rebalance with ⟨already, rfl⟩ | ⟨buyer, seller, q, step, inst, quo, sides⟩
  · exact ⟨already, rfl⟩
  · obtain ⟨_, _, _, _, rfl⟩ := step
    set trade := state.tradeOf buyer seller p q
    have tInst : trade.buyer.instrument = x := inst
    have tQuo : trade.buyer.quote = c := quo
    rcases sides with ⟨hb, hs, reach⟩ | ⟨hb, hs, reach⟩
    · have tb : trade.buyer.owner = H := hb
      have ts : trade.seller.owner = D := hs
      have owners : trade.buyer.owner ≠ trade.seller.owner := by rw [tb, ts]; exact distinct
      have tassets : trade.buyer.instrument ≠ trade.buyer.quote := by rw [tInst, tQuo]; exact assets
      obtain ⟨units, _⟩ := buyer_positions state.ledger trade owners tassets
      have wealth := marked_wealth_buyer state.ledger trade owners tassets
      rw [tb, tInst] at units
      rw [tb, tInst, tQuo] at wealth
      refine ⟨by rw [← reach]; exact units, ?_⟩
      unfold marked
      exact wealth
    · have tb : trade.buyer.owner = D := hb
      have ts : trade.seller.owner = H := hs
      have owners : trade.buyer.owner ≠ trade.seller.owner := by rw [tb, ts]; exact Ne.symm distinct
      have tassets : trade.buyer.instrument ≠ trade.buyer.quote := by rw [tInst, tQuo]; exact assets
      obtain ⟨units, _⟩ := seller_positions state.ledger trade owners tassets
      have wealth := marked_wealth_seller state.ledger trade owners tassets
      rw [ts, tInst] at units
      rw [ts, tInst, tQuo] at wealth
      refine ⟨by rw [← reach]; exact units, ?_⟩
      unfold marked
      exact wealth

/-- Interest changes only the money position, by the factor `R`. -/
theorem interest_effect {H : Holder} {x c : Asset} {R : ℝ} {mid next : MState Id Holder Asset}
    (assets : x ≠ c) (step : mid.Step (.flow (MarketMath.Pricing.Ledger.interest mid.ledger H c R)) next) :
    holding next.ledger H x = holding mid.ledger H x ∧
      holding next.ledger H c = holding mid.ledger H c * R := by
  subst step
  refine ⟨?_, interest_flow mid.ledger H c R⟩
  simp [holding, MarketMath.Pricing.Ledger.interest, assets]

/-- **The market's ledger follows the self-financing wealth.** -/
theorem realised_marked_wealth {g : Grid} {S₀ W₀ : ℝ} {Δ : List Bool → ℝ} {H D : Holder} {x c : Asset}
    (distinct : H ≠ D) (assets : x ≠ c) {history : List Bool} {state : MState Id Holder Asset}
    (realised : Realises g S₀ W₀ Δ H D x c history state) :
    marked state.ledger H x c (g.price S₀ history) = g.wealth S₀ W₀ Δ history := by
  induction realised with
  | start units money => simp [marked, units, money, Grid.wealth]
  | @round history state mid next move _ rebalance interest ih =>
      obtain ⟨units, kept⟩ := rebalance_effect distinct assets rebalance
      obtain ⟨units', money'⟩ := interest_effect assets interest
      have midMoney : holding mid.ledger H c = g.wealth S₀ W₀ Δ history - Δ history * g.price S₀ history := by
        have := kept.trans ih
        unfold marked at this
        rw [units] at this
        linarith
      simp only [marked, Grid.wealth]
      rw [units', money', units, midMoney]

/-- **Replication in the market.** If the market realises the CRR hedge along a path of
length `n`, the hedger's marked holdings equal the payoff. -/
theorem market_replication (g : Grid) (f : ℝ → ℝ) (n : ℕ) {S₀ : ℝ} (hS : S₀ ≠ 0) (hu : g.u ≠ 0)
    (hd : g.d ≠ 0) {H D : Holder} {x c : Asset} (distinct : H ≠ D) (assets : x ≠ c)
    {history : List Bool} (full : history.length = n) {state : MState Id Holder Asset}
    (realised : Realises g S₀ (g.value f n S₀) (g.hedge f n S₀) H D x c history state) :
    marked state.ledger H x c (g.price S₀ history) = f (g.price S₀ history) := by
  rw [realised_marked_wealth distinct assets realised]
  exact g.replicates f n hS hu hd history full

/-- **Uniqueness in the market.** If the market can realise a strategy along every path of
length `n` (the dealer is always available), and every such realisation ends with marked
holdings equal to the payoff, the initial money is the CRR value. -/
theorem market_unique_price (g : Grid) (f : ℝ → ℝ) (n : ℕ) (S₀ W₀ : ℝ) (Δ : List Bool → ℝ)
    {H D : Holder} {x c : Asset} (distinct : H ≠ D) (assets : x ≠ c)
    (available : ∀ history : List Bool, history.length = n →
      ∃ state : MState Id Holder Asset, Realises g S₀ W₀ Δ H D x c history state)
    (pays : ∀ (history : List Bool) (state : MState Id Holder Asset), history.length = n →
      Realises g S₀ W₀ Δ H D x c history state →
        marked state.ledger H x c (g.price S₀ history) = f (g.price S₀ history)) :
    W₀ = g.value f n S₀ := by
  apply g.unique_price f n S₀ W₀ Δ
  intro history full
  obtain ⟨state, realised⟩ := available history full
  rw [← realised_marked_wealth distinct assets realised]
  exact pays history state full realised

end MarketMath.Pricing.MarketHistory
