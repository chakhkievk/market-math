# Working on MarketMath

- Read SCOPE.md, the source catalog and the clause registry before editing venue semantics. Record the source version, legal and operational dates, applicability, exceptions, and dependencies in the same change.
- Put venue-specific structures under MarketMath/Markets. Add reusable abstractions only when their semantics and callers are clear. Keep partial domains and compatibility explicit.
- Document projections, discarded information, and the direction of their proven correspondence. Put unresolved statements in the research ledger and use theorem hypotheses for market assumptions.
- Run `lake build` and `python scripts/audit.py`. Add every new project theorem to MarketMathAudit.lean. Update statuses at clause granularity and retain a witness where a significant theorem could otherwise be vacuous.
