import MarketMath.Markets.US.Regulation.TradingUnits
import MarketMath.Markets.US.Nasdaq.Equity4.ObservedBook
import MarketMath.Markets.US.Nasdaq.Equity4.BookDisplay
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Order.Nat

/-! Equity 4 Rules 4703(b)–(c), 4756(c)(2) and 4763(e). One selected
security configuration supplies the unit used by entry, display and
Supplemental Order disposition. Raw quantities and prices use exact arithmetic. -/

namespace MarketMath.Nasdaq.Equity4

open US.RegNMS Rule4759 Rule4763

def ordinaryEntrySize (shares : Nat) : Prop := 1 ≤ shares ∧ shares ≤ 999999

def orderSizeClears (submittedShares : Rat) (shares : Nat) (sizeExceptionApplies : Prop) : Prop :=
  submittedShares = (shares : Rat) ∧ (ordinaryEntrySize shares ∨ sizeExceptionApplies)

theorem admitted_quantity_is_whole {submittedShares : Rat} {shares : Nat} {exception : Prop}
    (admitted : orderSizeClears submittedShares shares exception) :
    ∃ whole : Nat, submittedShares = (whole : Rat) := ⟨shares, admitted.1⟩

inductive SizeClass | oddLot | roundLotMultiple | mixedLot
  deriving DecidableEq

def classifySize (lot : RoundLot) (shares : Nat) : SizeClass :=
  if shares < lot.shares then .oddLot
  else if shares % lot.shares = 0 then .roundLotMultiple else .mixedLot

theorem mixed_lot_exceeds_one_lot {lot : RoundLot} {shares : Nat}
    (mixed : classifySize lot shares = .mixedLot) : lot.shares < shares := by
  unfold classifySize at mixed
  split at mixed
  · cases mixed
  · rename_i atLeast
    split at mixed
    · cases mixed
    · rename_i indivisible
      apply lt_of_le_of_ne (Nat.le_of_not_gt atLeast)
      intro same
      exact indivisible (same ▸ Nat.mod_self lot.shares)

/-- The entered price is the price field supplied to the System. Authorizations
for an absent field and any security-specific Rule 612 order are external. -/
def entryPriceClears (enteredPrice : Option Rat) (unpricedEntryPermitted : Prop)
    (schedule : TickSchedule) (coveredNMSInterest exemptFrom612 : Prop) : Prop :=
  match enteredPrice with
  | none => unpricedEntryPermitted
  | some price => price ≤ 19999999 / 100 ∧
      schedule.entryDisplayOrRankClears True coveredNMSInterest exemptFrom612 price

theorem priced_entry_respects_system_maximum {price : Rat} {unpriced covered exemption : Prop}
    {schedule : TickSchedule} (admitted : entryPriceClears (some price) unpriced schedule covered exemption) :
    price ≤ 19999999 / 100 := admitted.1

/-- The venue publishes shares rounded down to the largest multiple of the
operative lot that does not exceed this displayed aggregate. -/
def displayedWholeLots (lot : RoundLot) (aggregate : Nat) : Nat :=
  (aggregate / lot.shares) * lot.shares

theorem display_quotient_rounds_down (lot : RoundLot) (aggregate : Nat) :
    roundedDownToLot lot.shares aggregate (displayedWholeLots lot aggregate) := by
  refine ⟨⟨aggregate / lot.shares, ?_⟩, Nat.div_mul_le_self _ _, ?_⟩
  · change (aggregate / lot.shares) * lot.shares = (aggregate / lot.shares) • lot.shares
    simp
  · intro lots bound
    have mulBound : lots * lot.shares ≤ aggregate := by simpa [nsmul_eq_mul] using bound
    have quotient := (Nat.le_div_iff_mul_le (round_lot_positive lot)).mpr mulBound
    simpa [displayedWholeLots, nsmul_eq_mul] using Nat.mul_le_mul_right lot.shares quotient

structure SecurityUnits where
  operativeLot : Option RoundLot
  priceSchedule : TickSchedule
  nmsStock : Prop
  rule612ExemptAt : Rat → Prop
  /-- Evidence that this pricing schedule gives the System's minimum allowable
  increment for the referenced security and price, including relevant rules. -/
  tickScheduleGovernsShortRepricing : Rat → Prop

def SecurityUnits.lotAgreesWithAssignment {Day : Type*} [LinearOrder Day] (units : SecurityUnits)
    (calendar : RegulatoryCalendar Day) (day : Day) (assignment : RoundLotAssignment Day)
    (publishedLot : RoundLot) : Prop :=
  assignment.applies calendar day publishedLot ∧ units.operativeLot = some publishedLot

structure AcceptedOrderTerms where
  submittedShares : Rat
  shares : Nat
  price : Option Rat
  sizeExceptionApplies : Prop
  unpricedEntryPermitted : Prop

def AcceptedOrderTerms.clears (terms : AcceptedOrderTerms) (units : SecurityUnits) : Prop :=
  orderSizeClears terms.submittedShares terms.shares terms.sizeExceptionApplies ∧
    entryPriceClears terms.price terms.unpricedEntryPermitted units.priceSchedule units.nmsStock
      (∃ price, terms.price = some price ∧ units.rule612ExemptAt price)

def SecurityUnits.agreesWithPublishedQuote (units : SecurityUnits) (aggregate : DisplayAggregate Nat)
    (report : ReportedQuote Nat) : Prop :=
  (∃ lot, units.operativeLot = some lot ∧ aggregate.normalUnit = lot.shares) ∧
    aggregate.reports report ∧
    units.priceSchedule.entryDisplayOrRankClears True units.nmsStock
      (units.rule612ExemptAt report.price) report.price

theorem published_share_size_is_the_round_lot_quotient {units : SecurityUnits}
    {aggregate : DisplayAggregate Nat} {report : ReportedQuote Nat} {lot : RoundLot}
    (publish : units.agreesWithPublishedQuote aggregate report) (assigned : units.operativeLot = some lot) :
    report.shares = displayedWholeLots lot (aggregate.displayedAtOrBetter report.price) := by
  obtain ⟨actualLot, actualAssignment, useLot⟩ := publish.1
  have same := Option.some.inj (assigned.symm.trans actualAssignment)
  subst actualLot
  have reportedSize := publish.2.1.2.2.2
  rw [useLot] at reportedSize
  exact display_rounded_size_unique reportedSize (display_quotient_rounds_down _ _)

def SecurityUnits.agreesWithShortInitialPrice (units : SecurityUnits) (view : RestrictionView)
    (snapshot : SelectedSnapshot) (applicableOrdinaryReprice : Prop)
    (limit : SellLimit) (newPrice : Rat) : Prop :=
  view.operates ∧ applicableOrdinaryReprice ∧ view.bindsSelectedBid snapshot ∧
    ∃ bid, view.nationalBid = some bid ∧ initialRepriceApplies limit bid ∧
      units.tickScheduleGovernsShortRepricing bid ∧ view.minIncrement = units.priceSchedule.increment bid ∧
      newPrice = permittedPrice bid view.minIncrement

theorem ordinary_initial_short_reprice_is_above_bid {units : SecurityUnits} {view : RestrictionView}
    {snapshot : SelectedSnapshot} {applicable : Prop} {limit : SellLimit} {price : Rat}
    (reprice : units.agreesWithShortInitialPrice view snapshot applicable limit price) :
    ∃ bid, view.nationalBid = some bid ∧ bid < price := by
  obtain ⟨bid, reference, _, _, increment, rfl⟩ := reprice.2.2.2
  have positive : 0 < view.minIncrement := increment ▸ tick_increment_positive units.priceSchedule bid
  exact ⟨bid, reference, lt_add_of_pos_right bid positive⟩

universe u v i
variable {Security : Type u} {OrderId : Security → Type v}

/-- Quantity-only projection of an entry acceptance, observed book step,
aggregated quote publication, or ordinary initial short-sale repricing. -/
inductive UnitSensitiveAction (OrderId : Security → Type v)
  | book (action : BookAction OrderId (fun _ => Nat))
  | acceptEntry {security : Security} (order : OrderId security) (terms : AcceptedOrderTerms)
  | publishQuote (security : Security) (aggregate : DisplayAggregate Nat) (report : ReportedQuote Nat)
  | repriceShort {security : Security} (order : OrderId security) (limit : SellLimit) (newPrice : Rat)

structure UnitSensitiveEvidence (OrderId : Security → Type v) where
  book : BookEvidence OrderId
  units : Security → SecurityUnits
  ordinaryShortRepriceApplies : (security : Security) → OrderId security → Prop

def UnitSensitiveEvidence.agrees (evidence : UnitSensitiveEvidence OrderId)
    (before after : QuantityBook OrderId (fun _ => Nat)) : UnitSensitiveAction OrderId → Prop
  | .book action =>
      bookRule before after action ∧ evidence.book.agreesWithAction action ∧
      match action with
      | .disposeSupplemental (security := security) _ unit _ =>
          ∃ lot, (evidence.units security).operativeLot = some lot ∧ unit = lot.shares
      | _ => True
  | .acceptEntry (security := security) _ terms => terms.clears (evidence.units security)
  | .publishQuote security aggregate report =>
      (evidence.units security).agreesWithPublishedQuote aggregate report ∧ after = before
  | .repriceShort (security := security) order limit newPrice =>
      evidence.book.saleMark security order = .shortSale ∧
      (evidence.units security).agreesWithShortInitialPrice (evidence.book.shortSaleRestriction security)
        (evidence.book.quotations security) (evidence.ordinaryShortRepriceApplies security order)
        limit newPrice ∧ after = before

def withUnitSensitiveRules {Input : Type i}
    (candidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId))
    (observe : QuantityBook OrderId (fun _ => Nat) → Input → UnitSensitiveEvidence OrderId) :
    OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId) :=
  candidate.restrict fun before input action after => (observe before input).agrees before after action

/-- The observed listing-market assignment has a source security and a
validity interval. The supplied resolver relates the publication to the
security of this event, including UTP securities. -/
structure PublishedUnitView (Day : Type*) (Security : Type u) where
  day : Day
  operativeAssignment : Security → Option (RoundLotAssignment Day × RoundLot)

def PublishedUnitView.agrees {Day : Type*} [LinearOrder Day] (view : PublishedUnitView Day Security)
    (calendar : RegulatoryCalendar Day) (units : Security → SecurityUnits) (security : Security) : Prop :=
  ∃ assignment lot, view.operativeAssignment security = some (assignment, lot) ∧
    (units security).lotAgreesWithAssignment calendar view.day assignment lot

def withPublishedUnitRules {Input Day : Type*} [LinearOrder Day]
    (candidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId))
    (observe : QuantityBook OrderId (fun _ => Nat) → Input → UnitSensitiveEvidence OrderId)
    (calendar : RegulatoryCalendar Day) (publication : Input → PublishedUnitView Day Security) :
    OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId) :=
  (withUnitSensitiveRules candidate observe).restrict fun before input action _ =>
    let agrees := (publication input).agrees calendar (observe before input).units
    match action with
    | .book (.disposeSupplemental (security := security) ..) => agrees security
    | .publishQuote security .. => agrees security
    | _ => True

theorem published_round_lot_controls_supplemental_disposition {Input Day : Type*} [LinearOrder Day]
    {candidate : OpenSystem (QuantityBook OrderId (fun _ => Nat)) Input (UnitSensitiveAction OrderId)}
    {observe : QuantityBook OrderId (fun _ => Nat) → Input → UnitSensitiveEvidence OrderId}
    {calendar : RegulatoryCalendar Day} {publication : Input → PublishedUnitView Day Security}
    {before after : QuantityBook OrderId (fun _ => Nat)} {input : Input} {security : Security}
    {order : OrderId security} {unit : Nat} {disposition : ResidualDisposition}
    (step : (withPublishedUnitRules candidate observe calendar publication).step before input
      (.book (.disposeSupplemental order unit disposition)) after) :
    ∃ assignment lot, (publication input).operativeAssignment security = some (assignment, lot) ∧
      assignment.applies calendar (publication input).day lot ∧ unit = lot.shares := by
  obtain ⟨assignment, lot, published, valid, sameInternalLot⟩ := step.2
  obtain ⟨usedLot, assigned, useLot⟩ := step.1.2.2.2
  have same := Option.some.inj (assigned.symm.trans sameInternalLot)
  exact ⟨assignment, lot, published, valid, useLot.trans (congrArg RoundLot.shares same)⟩

theorem positive_supplemental_remainder_below_operative_lot_is_canceled
    {evidence : UnitSensitiveEvidence OrderId} {before after : QuantityBook OrderId (fun _ => Nat)}
    {security : Security} {order : OrderId security} {unit : Nat} {lot : RoundLot}
    {disposition : ResidualDisposition}
    (step : evidence.agrees before after (.book (.disposeSupplemental order unit disposition)))
    (assigned : (evidence.units security).operativeLot = some lot)
    (positive : 0 < before security order) (belowLot : before security order < lot.shares) :
    disposition = .cancelResidual ∧ after security order = 0 := by
  obtain ⟨actualLot, actualAssignment, useLot⟩ := step.2.2
  have same := Option.some.inj (assigned.symm.trans actualAssignment)
  subst actualLot
  obtain ⟨valid, quantity, _⟩ := step.1
  have outcome := supplemental_disposition_unique valid (.cancel positive (useLot.symm ▸ belowLot))
  subst disposition
  exact ⟨rfl, quantity⟩

end MarketMath.Nasdaq.Equity4
