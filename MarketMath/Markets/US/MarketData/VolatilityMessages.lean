import MarketMath.Information.WireBytes
import MarketMath.Markets.US.Nasdaq.Equity4.MarketWideCircuitBreakers

/-! UTP SIP v4.1, Nasdaq TotalView-ITCH 5.0, and CQS Pillar market-status
payloads. Timestamp fields retain their own clock origins. -/

namespace MarketMath.US.MarketData

open Wire
open Nasdaq.Equity4.Rule4121 (Level)

structure Thresholds where
  levelOne : Rat
  levelTwo : Rat
  levelThree : Rat
  deriving DecidableEq, BEq

def Thresholds.atLevel (prices : Thresholds) : Level → Rat
  | .one => prices.levelOne
  | .two => prices.levelTwo
  | .three => prices.levelThree

inductive MarketStatus
  | thresholds (value : Thresholds)
  | breached (level : Level)
  deriving DecidableEq

def decodeLevel (byte : UInt8) : Option Level :=
  if byte = ascii '1' then some .one
  else if byte = ascii '2' then some .two
  else if byte = ascii '3' then some .three
  else none

inductive TradingAction | halt | pause | quoteOnly | tradeResumed
  deriving DecidableEq, BEq

def decodeAction (byte : UInt8) : Option TradingAction :=
  if byte = ascii 'H' then some .halt
  else if byte = ascii 'P' then some .pause
  else if byte = ascii 'Q' then some .quoteOnly
  else if byte = ascii 'T' then some .tradeResumed
  else none

def priceAt (bytes : Bytes) (offset width decimals : Nat) : Rat :=
  (unsignedAt bytes offset width : Rat) / ((10 ^ decimals : Nat) : Rat)

namespace UTP

structure Header where
  origin : UInt8
  subMarket : UInt8
  sipUTCNanos : Nat
  participantUTCNanos : Nat
  token : Nat
  deriving DecidableEq

structure SecurityAction where
  symbol : Bytes
  action : TradingAction
  internalActionSequence : Nat
  effectiveUTCNanos : Nat
  reason : Bytes
  deriving DecidableEq

structure CenterAction where
  symbol : Bytes
  action : TradingAction
  effectiveUTCNanos : Nat
  center : UInt8
  deriving DecidableEq

inductive BandCause
  | opening | intraday | restated | suspended | reopening | outsideHours
  | overnightUpdate | overnightZero | unspecified
  deriving DecidableEq, BEq

def decodeBandCause (byte : UInt8) : Option BandCause :=
  if byte = ascii 'A' then some .opening
  else if byte = ascii 'B' then some .intraday
  else if byte = ascii 'C' then some .restated
  else if byte = ascii 'D' then some .suspended
  else if byte = ascii 'E' then some .reopening
  else if byte = ascii 'F' then some .outsideHours
  else if byte = ascii 'G' then some .overnightUpdate
  else if byte = ascii 'H' then some .overnightZero
  else if byte = ascii ' ' then some .unspecified
  else none

structure PriceBand where
  symbol : Bytes
  cause : BandCause
  effectiveUTCNanos : Nat
  low : Rat
  high : Rat
  deriving DecidableEq

structure AuctionCollar where
  symbol : Bytes
  internalActionSequence : Nat
  referencePrice : Rat
  upperPrice : Rat
  lowerPrice : Rat
  extensionNumber : Nat
  deriving DecidableEq

inductive Event
  | market (status : MarketStatus)
  | security (change : SecurityAction)
  | center (change : CenterAction)
  | bands (change : PriceBand)
  | collar (change : AuctionCollar)
  deriving DecidableEq

structure Message where
  header : Header
  event : Event
  deriving DecidableEq

def header (data : Bytes) : Header :=
  ⟨data[3]?.getD 0, data[4]?.getD 0, unsignedAt data 5 8, unsignedAt data 13 8,
    unsignedAt data 21 8⟩

def decode (data : Bytes) : Decode Message :=
  if data.length < 29 then .malformed
  else if !has data 1 'A' then .unrelated else
    let expected := header data
    let symbol := withoutRightPadding (slice data 29 11)
    if has data 2 'C' then
      if data.length = 53 && has data 0 '1' then
        .parsed ⟨expected, .market (.thresholds ⟨priceAt data 29 8 6, priceAt data 37 8 6, priceAt data 45 8 6⟩)⟩
      else .malformed
    else if has data 2 'D' then
      if data.length = 30 && has data 0 '1' then
        match decodeLevel (data[29]?.getD 0) with
        | some level => .parsed ⟨expected, .market (.breached level)⟩
        | none => .malformed
      else .malformed
    else if has data 2 'H' then
      if data.length = 59 && has data 0 '1' then
        match decodeAction (data[40]?.getD 0) with
        | some action => .parsed ⟨expected, .security ⟨symbol, action, unsignedAt data 41 4,
            unsignedAt data 45 8, withoutRightPadding (slice data 53 6)⟩⟩
        | none => .malformed
      else .malformed
    else if has data 2 'K' then
      if data.length = 50 && has data 0 '1' then
        match decodeAction (data[40]?.getD 0) with
        | some action => .parsed ⟨expected, .center ⟨symbol, action, unsignedAt data 41 8, data[49]?.getD 0⟩⟩
        | none => .malformed
      else .malformed
    else if has data 2 'P' then
      if data.length = 65 && has data 0 '1' then
        match decodeBandCause (data[40]?.getD 0) with
        | some cause => .parsed ⟨expected, .bands ⟨symbol, cause, unsignedAt data 41 8,
            priceAt data 49 8 6, priceAt data 57 8 6⟩⟩
        | none => .malformed
      else .malformed
    else if has data 2 'E' then
      if data.length = 69 && has data 0 '1' then
        .parsed ⟨expected, .collar ⟨symbol, unsignedAt data 40 4, priceAt data 44 8 6,
          priceAt data 52 8 6, priceAt data 60 8 6, unsignedAt data 68 1⟩⟩
      else .malformed
    else .unrelated

end UTP

namespace ITCH

structure Header where
  locate : Nat
  tracking : Nat
  nanosSinceMidnight : Nat
  deriving DecidableEq

def header (data : Bytes) : Header :=
  ⟨unsignedAt data 1 2, unsignedAt data 3 2, unsignedAt data 5 6⟩

/-- ITCH H reports the current state, including in the initial spin. -/
inductive StockTradingState
  | halted | paused | quotationOnly | tradingOnNasdaq
  deriving DecidableEq

def decodeStockTradingState (byte : UInt8) : Option StockTradingState :=
  if byte = ascii 'H' then some .halted
  else if byte = ascii 'P' then some .paused
  else if byte = ascii 'Q' then some .quotationOnly
  else if byte = ascii 'T' then some .tradingOnNasdaq
  else none

inductive Event
  | market (status : MarketStatus)
  | security (symbol : Bytes) (state : StockTradingState) (reason : Bytes)
  deriving DecidableEq

structure Message where
  header : Header
  event : Event
  deriving DecidableEq

def decode (data : Bytes) : Decode Message :=
  let envelope := header data
  if data.length < 11 then .malformed
  else if has data 0 'V' then
    if data.length = 35 ∧ envelope.locate = 0 then
      .parsed ⟨envelope, .market (.thresholds ⟨priceAt data 11 8 8, priceAt data 19 8 8, priceAt data 27 8 8⟩)⟩
    else .malformed
  else if has data 0 'W' then
    if data.length = 12 ∧ envelope.locate = 0 then
      match decodeLevel (data[11]?.getD 0) with
      | some level => .parsed ⟨envelope, .market (.breached level)⟩
      | none => .malformed
    else .malformed
  else if has data 0 'H' then
    if data.length = 25 then
      match decodeStockTradingState (data[19]?.getD 0) with
      | some state => .parsed ⟨envelope, .security (withoutRightPadding (slice data 11 8)) state
          (withoutRightPadding (slice data 21 4))⟩
      | none => .malformed
    else .malformed
  else .unrelated

end ITCH

namespace CQS

structure Message where
  participant : UInt8
  timestampOneRaw : Bytes
  status : MarketStatus
  deriving DecidableEq

def signedIndexAt (data : Bytes) (offset : Nat) : Rat := (signedAt data offset 8 : Rat) / 1000000

def decode (data : Bytes) : Decode Message :=
  if data.length < 26 then .malformed
  else if !has data 2 'M' then .unrelated else
    let origin := data[4]?.getD 0
    let timestamp := slice data 5 8
    let lengthField := unsignedAt data 0 2
    if has data 3 'K' then
      if data.length = 51 ∧ lengthField = 51 then
        .parsed ⟨origin, timestamp, .thresholds
          ⟨signedIndexAt data 26, signedIndexAt data 34, signedIndexAt data 42⟩⟩
      else .malformed
    else if has data 3 'L' then
      if data.length = 28 ∧ lengthField = 28 then
        match decodeLevel (data[26]?.getD 0) with
        | some level => .parsed ⟨origin, timestamp, .breached level⟩
        | none => .malformed
      else .malformed
    else .unrelated

end CQS
end MarketMath.US.MarketData
