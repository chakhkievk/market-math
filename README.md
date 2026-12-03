# MarketMath

## The market as a mathematical object

`MarketMath/Core` defines the market itself, before any exchange rulebook. It contains no statistics, no probability and no behavioural or equilibrium assumptions.

| Object | Definition | What is proved |
|---|---|---|
| Ledger (`Core/Ledger`) | `Asset → Holder →₀ G`: finitely supported signed positions in any additive group | Supply is a group homomorphism. A movement conserves supply iff it lies in its kernel. Two ledgers are internally reachable from each other iff they have equal supply |
| Order (`Core/Order`) | A conditional offer: owner, instrument, quote asset, side, optional limit, quantity | Price priority is a strict order. A market order is just an order with no limit |
| Trade (`Core/Trade`) | Buyer order, seller order, price, quantity, and its ledger movement | Trades conserve every asset. A common acceptable price exists iff the orders cross. Nobody trades past their limit. Total surplus is `(bid − ask)·q` whatever the price |
| Priority (`Core/Priority`) | Any strict relation that refines price | A priority-respecting selection always trades at the best price |
| Call auction (`Core/Auction`) | Demand and offered supply *derived* from submitted orders | Demand is antitone and supply monotone. Maximal volume is attained at a submitted sell limit |
| Market (`Core/Market`) | A labelled transition system on (ledger, live orders). External events: submit, cancel, partial cancel (`reduce`), flow. Internal events: admissible trades | Supply changes exactly by external flows on every history. Remaining quantities stay nonnegative. No trade is possible iff no active pair crosses, so every quiescent market has a strictly positive spread |
| Single-price batch (`Core/SinglePrice`) | A run of ordinary trades at one price. Demand and offer at that price are computed from the live book | Each trade lowers demand and offer by exactly its quantity, so no batch at one price can exceed the demand or the offer at that price |
| Stateful venue (`Core/StatefulVenue`) | A venue with its own internal state and internal steps (for example reserve refresh) | Dropping internal steps turns every venue history into a universal one, so all core theorems still hold |
| Agents (`Core/Agents`) | Each participant is a program from its own observation history to an action, acting for one account. External agents (issuers, custodians) move ledger flows. A scheduler chooses who acts, and the venue engine executes trades | Given the programs and the schedule, the whole evolution is unique, so market values are functions of (programs, schedule). Every population history is a venue history, and supply changes only through external agents' flows. Programs can be required to be Turing-computable, time-bounded or polynomial-time (Mathlib `Turing.FinTM2`) |
| Timed agents (`Core/Timed`) | A decision takes as many ticks as the agent's program runs, measured in Turing-machine steps if wanted. Actions in flight are judged on arrival | Nothing in flight is ever overdue. When an action arrives, no action due earlier is still in flight. Of two agents observing together, the faster machine reaches the market first |
| Settlement (`Core/Settlement`) | Settled custody and open obligations next to the economic ledger. Trades book obligations, settlement and netting are internal steps | Economic ownership = custody + open obligations, always. They coincide once nothing is open. Obligations stay balanced, so settlement never changes custody supply, and netting keeps every net pending position |
| Ecosystem (`Core/Ecosystem`) | Several venues, each order resting at one. Each venue has its rulebook, under national order protection | Every trade happens at one venue under its rules and within all protected quotes elsewhere. The national best bid and offer emerge as bounds outside a crossed market. Under Rule 611(b)(4) a crossed protected market lifts order protection; it does not freeze other venues |
| Venue (`Core/Market`) | A rulebook is a restriction of the universal step relation | Every venue history is a universal history, so every core theorem holds on every venue |

`Markets/US/NationalMarket` instantiates the ecosystem with Nasdaq's full venue rule as one venue, so the US national market is an instance of the object.

The remaining factoring is done as well. Intermarket sweep orders are the exception to order protection: a trade through a protected quotation requires a sweep of it. Settlement fails roll to later dates and obligations can be novated through a central counterparty, which stays flat. Special closing runs execute at the band-limited selected price. Minimum Quantity entry runs execute as universal trades that leave exactly the certified residual. A concrete Turing machine (`Examples/PolyTimeAgent`) witnesses a polynomial-time agent, and `Examples/SpecialCloseWitness` gives a fully valid hybrid special closing run executed on the universal market. NSCC operations follow the published Rules & Procedures. `Clearing/CNSAllocation` covers Procedure VII priority allocation, Buy-In Intents with their N+1/N+2 schedule and Retransmittal Notices, and receipts and deliveries as balanced ledger movements that leave NSCC flat. `Clearing/LossAllocation` covers the Rule 4 waterfall: the defaulter's deposit, then the Corporate Contribution, then pro rata rounds under Loss Allocation Caps, which provably allocate every loss in finitely many rounds.

**Production data.** The Nasdaq NOII capture of May 9, 2022 matches the TotalView-ITCH § 1.6 schedule exactly (`Examples/NOIICapture`): every 10 s from 9:25 and 15:50, every second from 9:28 and 15:55, and every 5 s for the Extended Trading Close. Each full cycle covers every symbol and finishes within its second. One security's complete production day (January 30, 2019) is decoded and replayed in the Lean kernel (`Examples/ItchProductionReplay`). The whole 368-million-message day replays under the same semantics with no rejection (`scripts/itch_replay.py`).

**What can be guaranteed** (`Core/Gain`). With no external flows, trading is zero-sum: one holder's strict ledger gain is another's strict loss, and not all can gain. Without counterparties nothing moves, since self-trades cancel on the ledger. A run class that contains the idle run guarantees nothing, so any possibility result needs a fairness hypothesis. A round trip against a quiescent book loses at least the spread. A crossed book of distinct owners is genuine ledger arbitrage, which venue freezes (halts, pauses) remove on one venue. Across venues, Rule 611(b)(4) leaves it open. Wash trades leave the ledger fixed but can set the last trade price, and with it a last-price valuation, to any value. Nasdaq's AIQ blocks them only within one active AIQ group (`CoreWashTrades`).

Concrete market structure is therefore derived, not assumed: the order book is the set of live orders, best prices and the spread are functions of the state, and supply and demand curves are functions of the submitted orders. The Nasdaq Rule 4757(a)(1) ordinary rank is connected to this layer in `Markets/US/Nasdaq/Equity4/CoreBridge`. It is proved there to be a strict order that refines price, so Nasdaq best-price execution follows from the universal theorem. In `CoreRefinement`, Nasdaq is a `Core.Venue`. Every Nasdaq step projects to a step allowed by the Rule 4757 quantity book, and the core conservation theorem is instantiated for Nasdaq. `CoreLifting` proves the converse: every allowed Rule 4757 book step is the projection of a short universal history. Executions need the two orders to face each other, and self-match cancels need nonnegative quantities. So the Nasdaq quantity book is exactly the universal market seen through the projection. `CoreVenue` adds quote, short-sale, LULD and market-wide circuit-breaker evidence as conditions on every Nasdaq trade. It proves that a newly declared halt freezes the book: a crossed book that the universal market would clear stays crossed on Nasdaq. Locked and crossed markets thus follow from venue rules, not from the market itself. `CoreAuction` makes Nasdaq crosses runs of ordinary trades confined to the fills of a valid `Auction.Run` at its selected price. Continuous trading in the security is suspended during the cross, and the volume bound above holds for every cross. `CoreCrossExecution` proves the converse. From any state that holds the run's orders with enough remaining quantity, the run's fills execute one by one on the Nasdaq venue. Each order is debited by exactly its Rule 4753 allocation, other securities are untouched, and the traded volume equals the run's paired shares, which is therefore at most universal demand and offer. `Examples/NasdaqAuction` executes the verified closing cross to completion on the universal market. `CoreAuctionCancellations` realises failed-opening and closing-contingency cancellations as runs of ordinary cancels with exactly Nasdaq's book effect. `CoreReserve` makes the Rule 4703(h) reserve ledger the internal state of a stateful Nasdaq venue. It proves that each order's displayed and hidden pieces always add up to its universal remaining quantity. `CoreMinimumQuantity` adds the resting Rule 4703(e) gate, proves it matches Nasdaq's whole-share gate, and shows that it can keep a crossed book from trading. `CoreRouting` treats a routed lot as a universal order whose shares are temporarily at another market center. The Rule 4758 lot ledger is venue state, and away fills are universal trades against orders at that center. It proves that every routed share is always accounted for: still remaining in the universal market, executed away, cancelled, or released. `CoreEntryChecks` forbids self-trades of one AIQ group and realises each AIQ cancellation strategy (cancel oldest or newest, decrement both) as universal cancels and partial cancels with exactly Nasdaq's effect. It also proves that an order Limit Order Protection rejects can never enter. `Examples/Core` shows that the hypotheses of the main theorems are satisfiable.

## Venue layer

MarketMath is a Lean 4 and Mathlib project for deductive research on market mechanisms. Its Nasdaq book projection connects security-indexed orders and histories to quote provenance, price checks, executions, and corporate-action cancellations. The post-trade modules link execution facts to anonymous participant reports and encode contractual settlement deadlines and same-day broker-dealer workflow duties. Regulation NMS Rule 611 supplies a separate model of the required policies and trade-through exceptions. See the [versioned scope](SCOPE.md) for applicable revisions.

The routing contracts cover selected public strategy conditions, away-lot accounting and broker controls. They connect returned shares to the book quantity update and describe the dispatch-time quantity needed to qualify as an intermarket sweep order. The [coverage inventory](COVERAGE.md) states which clauses and interactions have been verified.

The closing contracts connect ordinary and special auction allocations to the common Nasdaq order quantity state. They include the national regular-hours pause conditions for LULD Closing Cross admission and the contingency hierarchy for official closing-price sources and order cancellation.

The regular-hours LULD and Rule 4120 contracts also apply price bands to Nasdaq display, continuous execution, order repricing and cancellation, and to an order-lot dispatch. The effective processor state and order attributes enter through explicit evidence.

The Rule 4121 market-wide controls wrap that same book. Declaring a market-wide halt preserves resident orders and blocks executions. Security-specific reopenings and the Level 3 session floor govern when trading may resume.

The volatility feed adapters replay MoldUDP64 datagrams for UTP and native Pillar blocks for CQS. They connect either processor's announcement to the same Rule 4121 transition. A separate path connects regular UTP LULD band updates to the Nasdaq order guards. The TotalView-ITCH decoder represents the corresponding direct-feed status and threshold messages.

The displayed-order replay derives order quantities and executions from TotalView-ITCH. The OUCH adapter resolves account, channel and exchange references and connects the two execution reports to the same Rule 4757 book debit. It can also match a reserve order's secondary publication reference with the observed ITCH fill.

Rule 4703(h) shares that book through a reserve ledger with separate displayed portions and hidden quantity. The specification covers the initial split, portion debits, selected replenishment, posting races and publication order.

Rule 4703(e) connects each Minimum Quantity entry mode to the executed shares and disposition of the residual in the same book. The related contracts check resting orders, cross eligibility, the separate Extended Trading Close, and the original minimum on MIDP returns.

## Reproduce the build and audit

With Git, elan and Python 3.11 or later installed, run from this directory.

```sh
lake update
lake exe cache get Mathlib.Logic.Relation Mathlib.Basic.ExistsUnique Mathlib.Data.Set.Basic Mathlib.Algebra.Group.Nat.Defs Mathlib.Order.Nat Mathlib.Algebra.Order.Ring.Unbundled.Rat
lake build
python scripts/audit.py
```

Lean is pinned at v4.34.1. Offline, the Mathlib packages can be copied from another local project that pins the same Mathlib commit into `.lake/packages`. `lake build` then reuses them. The Lake configuration pins Mathlib v4.34.1 by commit. For a checkout with the included manifest, Lake uses the resolved dependency revisions directly. The cache step is an optional shortcut for obtaining precompiled Mathlib imports. The audit checks reported theorem axioms, registry linkage, and coverage structure.

To replay the compiled declaration closure through Lean's kernel in a fresh environment, run `lake env leanchecker --fresh MarketMath.Examples.MinimumQuantity`.

- [Scope](SCOPE.md) and [sources](SOURCES.md) identify the reference slice and primary evidence.
- [Architecture](ARCHITECTURE.md), [foundations](FOUNDATIONS.md) and [assumptions](ASSUMPTIONS.md) document the mathematical choices and preservation obligations.
- [Coverage](COVERAGE.md), the [rule registry](research/rule_registry/rules.json) and the [coverage matrix](research/coverage/matrix.json) give the frontier of verified work.
- [Semantic mappings](research/semantic_mappings/nasdaq-equity4.md) connect the predicates to the clauses.
- [Quote, short-sale and settlement semantics](research/semantic_mappings/feeds-short-sales-and-settlement.md) give the evidence and preservation boundaries.
- [Routing, ISO and market-access semantics](research/semantic_mappings/routing-iso-market-access.md) map the venue and regulatory predicates to the clauses and used inputs.
- [Units, price increments and fees](research/semantic_mappings/units-ticks-and-fees.md) maps the operative lot, price-grid and execution-fee projections.
- [Nasdaq auctions and closing publications](research/semantic_mappings/nasdaq-auctions-and-closing.md) maps the allocations, price criteria, book effects and official-price sources.
- [LULD price bands and Nasdaq order handling](research/semantic_mappings/luld-price-bands-and-order-lifecycle.md) maps the national reference, quote and exception rules to the corresponding venue gates and order transitions.
- [Nasdaq market-wide circuit breakers](research/semantic_mappings/nasdaq-market-wide-circuit-breakers.md) maps index thresholds, session boundaries and collar transitions to the book and its reopening cross.
- [Volatility feed reception](research/semantic_mappings/volatility-feed-reception.md) maps protocol bytes, receipt evidence, regular price bands and security-level resumption to the shared book.
- [Nasdaq order and execution feeds](research/semantic_mappings/nasdaq-order-and-execution-feeds.md) maps public display replay and private execution receipts to the order identity and share-debit rules.
- [Nasdaq Reserve Size](research/semantic_mappings/nasdaq-reserve-size.md) maps entry, visible and hidden portions, replenishment and priority to the quantity book.
- [Nasdaq Minimum Quantity](research/semantic_mappings/nasdaq-minimum-quantity.md) maps aggregate and individual matching, hidden posting, auction eligibility and MIDP returns to the relevant venue clauses.
- [Roadmap](ROADMAP.md) gives the continuation order and acceptance conditions.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
