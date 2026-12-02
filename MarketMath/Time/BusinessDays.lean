import Mathlib.Order.Defs.LinearOrder

/-! Business days are selected on an ordered calendar. These relations require
calendar evidence and do not assume there is always a next business day. -/

namespace MarketMath

universe u
variable {Day : Type u} [LinearOrder Day]

def NextBusinessDay (businessDay : Day → Prop) (start next : Day) : Prop :=
  start < next ∧ businessDay next ∧
    ∀ day, start < day → businessDay day → next ≤ day

theorem next_business_day_unique {businessDay : Day → Prop} {start first second : Day}
    (x : NextBusinessDay businessDay start first) (y : NextBusinessDay businessDay start second) :
    first = second :=
  le_antisymm (x.2.2 second y.1 y.2.1) (y.2.2 first x.1 x.2.1)

def BusinessDaysAfter (businessDay : Day → Prop) : Nat → Day → Day → Prop
  | 0, start, day => start = day
  | n + 1, start, day =>
    ∃ next, NextBusinessDay businessDay start next ∧ BusinessDaysAfter businessDay n next day

theorem business_days_after_unique {businessDay : Day → Prop} {n : Nat}
    {start first second : Day} (x : BusinessDaysAfter businessDay n start first)
    (y : BusinessDaysAfter businessDay n start second) : first = second := by
  induction n generalizing start with
  | zero => exact x.symm.trans y
  | succ n ih =>
    obtain ⟨stepX, nextX, restX⟩ := x
    obtain ⟨stepY, nextY, restY⟩ := y
    have same := next_business_day_unique nextX nextY
    subst stepY
    exact ih restX restY

end MarketMath
