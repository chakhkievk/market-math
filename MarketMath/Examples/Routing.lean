import MarketMath.Examples.MarketInterfaces

namespace MarketMath.Examples.Routing

open Nasdaq.Equity4.Rule4758 US.RegNMS

def outboundLot : Lot Unit Nat where
  location := .away ()
  remaining := 100
  executedAway := 0
  canceled := 0
  released := 0

def filledLot : Lot Unit Nat :=
  { outboundLot with remaining := 60, executedAway := 40 }

def returnedLot : Lot Unit Nat :=
  { filledLot with location := .returned () 600 }

theorem partial_away_fill_can_return_with_sixty_shares :
    LotRule .scan outboundLot filledLot (.fill () 40) ∧
      LotRule .scan filledLot returnedLot (.receiveReturn () 600) ∧
      returnedLot.location = .returned () 600 ∧ returnedLot.remaining = 60 :=
  ⟨⟨rfl, by decide, by decide, rfl⟩, ⟨rfl, by decide, rfl⟩, rfl, rfl⟩

theorem exact_two_minute_boundary_is_in_list_closing_window :
    listClosingWindow 57480 57600 := ⟨by decide +kernel, by decide +kernel⟩

def protectedOfferDispatch : SweepDispatch Unit Bool Unit where
  quote _ :=
    { security := (), center := true, side := .offer, price := 9, automatedCenter := True,
      effectivePlanDissemination := True, automatedVenueBest := True }
  atDispatch := {()}
  displayed _ := 50
  additionalISOQuantity _ := 50

def crossVenueBuy : SweepLimit Unit Bool where
  security := ()
  center := false
  side := .buy
  limit := 10
  markedISO := True

theorem full_displayed_offer_covered_at_iso_dispatch :
    crossVenueBuy.targets (protectedOfferDispatch.quote ()) (fun _ => True) ∧
      protectedOfferDispatch.satisfies600 crossVenueBuy (fun _ => True) := by
  constructor
  · refine ⟨rfl, by decide, ⟨trivial, trivial, trivial, trivial⟩, ?_, rfl⟩
    change (9 : Rat) < 10
    decide +kernel
  · refine ⟨trivial, trivial, ?_⟩
    intro key present targeted
    exact Nat.le_refl 50

def canceledIncident : IncidentEvidence Unit where
  resultingErrorPositions := {()}
  determinedInformationAccurateAndSufficientIncludingClearing := True
  determinedTimeSufficientUnderOrdinaryClearingDeadlines := True
  determinedToCancelAllAffectedOrders := True
  determinationAndAssignmentsNondiscriminatory := True
  retainedDeterminationAssignmentAndLiquidationRecords := True
  liquidationAsSoonAsPracticable := True
  thirdPartyBrokerHasCompleteTimeAndPriceDiscretion := True
  nesExercisedNoInfluenceOrControlOverTrading := True
  effectiveReasonablyDesignedLiquidationInformationControls := True

theorem cancel_all_incident_can_liquidate_full_position_set :
    canceledIncident.resolves (.liquidate {()}) :=
  ⟨trivial, trivial, rfl, (fun conditions => conditions.2.2 trivial),
    trivial, trivial, trivial, trivial⟩

end MarketMath.Examples.Routing
