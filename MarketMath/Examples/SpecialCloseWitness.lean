import MarketMath.Examples.NasdaqAuction
import MarketMath.Markets.US.Nasdaq.Equity4.CoreSpecialClose

/-! # Witness: a valid special closing run, executed on the universal market

A hybrid closing cross (Rule 4754(b)(7)) after a halt that began at 15:50:50 ET. The
initial auction reference is 10 and the latest published auction collar is `[9, 11]`.
With threshold fraction `1/10`, the threshold extension is `max 1 (10/10) = 1`, so the
special-close band is `[8, 12]`. One buy and one sell, five shares each, limit 10, cross
at 10.

* `hybrid_close_is_valid`: the run satisfies every clause of `SpecialCloseRun.valid`.
  It is admitted, conducted at 16:00, bounded by the threshold prices, has consistent
  views, the executable and unmatched scores, a band-limited selection and a maximal
  allocation, with no late LOC interest;
* `special_close_executes`: its fill is an admitted step of the Nasdaq venue with special
  closing runs;
* `special_close_excludes_other_prices`: no trade at another price is admitted.

The special-close theorems of `CoreSpecialClose` therefore have satisfiable hypotheses.
-/

namespace MarketMath.Examples.SpecialCloseWitness

open MarketMath.Core MarketMath.Nasdaq.Equity4 MarketMath.Nasdaq.Equity4.Auction
open MarketMath.Nasdaq.Equity4.CoreSpecialClose MarketMath.Examples.Auctions
open MarketMath.Examples.NasdaqAuction

def hybridEvidence : HybridClosingEvidence where
  nasdaqListed := True
  haltReason := .subparagraphB1Bi
  observedHaltMatchesReason := True
  displayOnlyBeganAt := 57100
  haltStartedAt := 57050
  haltInEffectAt := 57100
  initialAuctionReference := 10
  latestPublishedAuctionCollar := ⟨9, 11⟩
  thresholdFraction := 1 / 10
  ioRepriceIncrement := 1 / 100
  applicableSettingsAndIncrement := True

def band : PriceBand := ⟨8, 12⟩

theorem band_is_threshold : band = hybridEvidence.thresholdPrices := by
  simp only [band, HybridClosingEvidence.thresholdPrices, hybridThresholdExtension, hybridEvidence]
  norm_num

def hybridRun : SpecialCloseRun Bool where
  context := .hybrid hybridEvidence
  conductedAt := 57600
  band := band
  forPriceSelection := symmetricMatchView
  forActualExecution := symmetricMatchView
  lateLOCEntry _ := none
  interestCountedForPriceTie := [false, true]
  prices := uniquePrice
  possibleFallbackPrices := ∅
  fallbackImbalance := .balanced
  selectedPrice := 10
  fills := [fiveShareFill]

theorem hybrid_admitted : hybridRun.context.admitted := by
  refine ⟨trivial, trivial, ?_, ?_, ?_, ⟨?_, ?_⟩, trivial, ?_⟩ <;>
    norm_num [hybridRun, hybridEvidence]

theorem hybrid_maximizes : symmetricMatchView.maximizesAt .hybridClosing 10 [fiveShareFill] :=
  two_eligible_orders_attain_five_share_maximum_for_cross .hybridClosing

/-- **A valid special closing run exists.** -/
theorem hybrid_close_is_valid : hybridRun.valid := by
  have onlyCandidate {price : Rat} (h : price ∈ uniquePrice.considered) : price = 10 := h
  refine ⟨hybrid_admitted, rfl, ⟨band_is_threshold, by norm_num [hybridRun, band, PriceBand.ordered]⟩, ?_, ?_,
    ⟨?_, ?_⟩, ⟨by norm_num [band, PriceBand.contains, hybridRun], Or.inl ?_⟩, hybrid_maximizes,
    by decide, ?_⟩
  · -- The selection and execution views agree; there is no imbalance-only interest.
    refine ⟨rfl, fun order => ⟨rfl, rfl, Iff.rfl, fun io => ?_, fun _ => rfl⟩⟩
    cases order <;> cases io
  · intro price considered
    obtain rfl := onlyCandidate considered
    exact ⟨[fiveShareFill], hybrid_maximizes, rfl⟩
  · -- Both orders are counted for the hybrid tie criterion (class `other`).
    refine ⟨by decide, fun order => ⟨fun _ => ⟨by cases order <;> decide, trivial, Or.inr rfl⟩, fun _ => ?_⟩⟩
    cases order <;> simp [hybridRun]
  · intro price considered
    obtain rfl := onlyCandidate considered
    refine ⟨[fiveShareFill], hybrid_maximizes, by decide, fun _ _ => Nat.zero_le _⟩
  · -- 10 is the only considered price inside the band, hence the residual tier.
    have inBand : (10 : Rat) ∈ (uniquePrice.within band.prices).considered :=
      ⟨rfl, by norm_num [band, PriceBand.prices, PriceBand.contains]⟩
    have only {price : Rat} (h : price ∈ (uniquePrice.within band.prices).considered) :
        price = 10 := h.1
    exact ⟨⟨⟨inBand, fun _ _ => le_rfl⟩, fun _ _ => le_rfl⟩,
      Or.inl (fun _ inTier => only inTier.1.1)⟩
  · intro order entry none_eq
    cases none_eq

def specialEnv : SpecialEnvironment Oid ℕ ℕ ℕ :=
  { env with specialIn := fun _ _ => some hybridRun }

theorem special_close_executes :
    ∃ next, (withSpecialClose specialEnv).system.step closingBook
      (.trade ⟨(), false⟩ ⟨(), true⟩ 10 5) () next := by
  refine ⟨_, ⟨by simp [closingBook], by simp [closingBook], by decide, ?_, rfl⟩,
    ⟨(), false, true, rfl, rfl⟩, (), false, true, rfl, rfl, ?_⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, by norm_num [State.tradeOf], ?_, ?_, ?_, ?_⟩ <;>
      norm_num [State.tradeOf, closingBook, buyTerms, sellTerms, Core.Order.Accepts]
  · refine ⟨hybrid_close_is_valid, rfl, fiveShareFill, List.mem_singleton_self _, rfl, rfl, ?_⟩
    norm_num [fiveShareFill]

theorem special_close_within_band (next : S) (step : (withSpecialClose specialEnv).system.step closingBook
      (.trade ⟨(), false⟩ ⟨(), true⟩ 10 5) () next) : hybridRun.band.contains 10 :=
  special_trade_within_band (env := specialEnv) rfl step

theorem special_close_excludes_other_prices (price quantity : ℚ) (away : price ≠ 10) (next : S) :
    ¬ (withSpecialClose specialEnv).system.step closingBook
      (.trade ⟨(), false⟩ ⟨(), true⟩ price quantity) () next :=
  CoreSpecialClose.special_excludes_other_prices (env := specialEnv) (run := hybridRun) rfl away

end MarketMath.Examples.SpecialCloseWitness
