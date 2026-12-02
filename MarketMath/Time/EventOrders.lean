import Mathlib.Data.Set.Basic

namespace MarketMath

universe e c t v

/-- Strict causal precedence among events, possibly leaving events incomparable. -/
structure Causality (Event : Type e) where
  precedes : Event → Event → Prop
  irrefl : ∀ event, ¬ precedes event event
  trans : ∀ ⦃a b c⦄, precedes a b → precedes b c → precedes a c

theorem Causality.cannot_reverse {Event : Type e} (C : Causality Event) {a b : Event}
    (h : C.precedes a b) : ¬ C.precedes b a :=
  fun reverse => C.irrefl a (C.trans h reverse)

/-- A reading is indexed by the clock that supplied it. The fiber may be empty,
singleton or larger, depending on the meaning of the readings in the instance. -/
abbrev ClockReadings (Event : Type e) (Clock : Type c) (Reading : Clock → Type t) :=
  (clock : Clock) → Event → Set (Reading clock)

/-- Each venue supplies its own event carrier and processing precedence. -/
abbrev ProcessingOrders (Venue : Type v) (EventAt : Venue → Type e) :=
  (venue : Venue) → Causality (EventAt venue)

end MarketMath
