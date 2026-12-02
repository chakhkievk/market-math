# Mathematical ontology

| Construction | Why it fits | Current use or extension condition |
|---|---|---|
| Sets and relations | Admissibility, transition outcomes and possible worlds are predicates on arbitrary carriers | Used with Mathlib sets and reflexive-transitive closure |
| Functions and partial functions | A total function suits a supplied conversion or field. A partial update needs a domain and uniqueness evidence | The residual quantity relation has an explicit domain and unique outputs on that domain under cancellation |
| Dependent types | Units and observations have meaning only relative to the owning instrument, participant or clock | Used for participant signals and clock readings. Instrument-dependent quantities are planned with the instrument model |
| Partial orders and event structures | Causality allows incomparable events, and venue processing uses its own event carrier | Strict causal precedence now. Add conflict/enabling structure when a protocol requires it |
| Posets and lattices | Interest or information states may admit order-theoretic bounds | Use suprema or infima only after identifying the specific carrier and existence conditions |
| Graphs and directed multigraphs | Multiple channels may connect the same endpoints with different protocols | Use when modeling channel identity and transport. Topology can be unknown to participants |
| Hypergraphs | One interaction can refer to several institutions or obligations at once | Consider for contracts with independent roles when product relations do not preserve role incidence |
| Semigroups and monoids | Quantity addition and composition of compatible traces carry algebraic laws | Additive balance. Finite path composition via Mathlib reachability |
| Abelian groups and homomorphisms | Positions are signed and finitely supported per asset. Supply is a group homomorphism | `Core/Ledger`: positions form `Asset → Holder →₀ G`. Conserving movements are exactly the kernel of supply, and internal reachability is exactly a supply fibre |
| Modules and vector spaces | Useful for quantities when the exact scalar action is justified | Deferred pending currency, asset and issuance semantics |
| Category theory | Compositional equivalence may require maps preserving behavior and interface | Defer until identity, composition and an appropriate observational equivalence have explicit definitions |
| Combinatorics | Applies to allocation and documented tie-breaking on defined candidate sets | `Core/Auction`: demand and supply schedules are monotone sums over finite order sets. Maximal volume is attained at a submitted limit. Tie-breaking stays venue-specific |
| Topology and metric spaces | Physical time or network uncertainty may have exact geometric constraints | Add only with a documented topology, metric or limit argument |
| Measure theory | Appropriate for measures when the mechanism explicitly requires them | Deferred |
| Temporal logic | Expiry, eventual delivery or settlement deadlines depend on time and traces | Defer until timed traces, exceptions and progress assumptions are pinned |
| Transition systems | A relation can admit several possible labeled outputs and arbitrary open inputs | `Core/Market` is the universal market: one labelled relation on (ledger, live orders). A venue is a restriction, and a stateful venue is a product with venue state. Nasdaq's book is a projection, proved both sound and complete |
| Computability and complexity | Participants are programs. Their observations are private and their programs unknown | `Core/Agents`: theorems quantify over all programs, or over programs computed by Mathlib Turing machines within a step bound or in polynomial time |
| Timed transition systems | Decisions take time and actions in flight can go stale | `Core/Timed`: a queue of actions with due times. A clock tick is allowed only when nothing is due, which makes faster programs win races |
| Game theory | Roles and allowed moves can support strategic analysis once objectives or preferences are explicit | Deferred. Participants supply actions without behavioral assumptions |
| Information theory | Participant indistinguishability needs no distribution. Quantitative entropy requires further structure | Possible-world sets now. Quantitative measures deferred |

Enabled is the existence of an output and successor for a particular state and input. For wire, compatibility is the supplied relation on both local and exterior labels. The reachability projection theorem gives a sound direction from wired to local paths. The witness with a sender of 2 or 3 and a receiver starting at zero disproves the converse for arbitrary compatibility.

## The market as an object

The universal market (`MarketMath/Core`) is the primary object. Its state is a ledger and a finite set of live orders. Its events are submissions, cancellations, partial cancellations and external ledger flows, which form the open boundary, together with admissible trades. Nothing about prices, spreads, depth, supply and demand curves or auction volume is primitive: each is a function of the state or the submitted orders, and its properties are theorems. A concrete venue is a further condition on universal steps, so a venue can only remove behaviour, never add it. Every universal theorem therefore holds on every venue. Several familiar market phenomena appear only after restriction, for example crossed books that persist during a halt, under a Minimum Quantity gate or between orders of one AIQ group. The witnesses prove that these phenomena come from venue rules and not from the universal market.

