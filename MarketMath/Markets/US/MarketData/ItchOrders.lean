import MarketMath.Markets.US.MarketData.VolatilityReplay

/-! TotalView-ITCH 5.0 §§1.2.1 and 1.3–1.5. The displayed order reference
belongs to one Nasdaq trading day. Trade notices also carry a match number
and preserve separate execution, aggregate-print and break observations. -/

namespace MarketMath.US.MarketData.ITCH

open Wire Nasdaq.Equity4.Rule4757

deriving instance DecidableEq for Side

structure Directory where
  symbol : Bytes
  marketCategory : UInt8
  financialStatus : UInt8
  roundLotShares : Nat
  roundLotsOnly : UInt8
  issueClass : UInt8
  issueSubtype : Bytes
  authenticity : UInt8
  shortSaleThreshold : UInt8
  ipoFlag : UInt8
  luldTier : UInt8
  etpFlag : UInt8
  etpLeverageInteger : Nat
  inverseIndicator : UInt8
  deriving DecidableEq

structure AddOrder where
  reference : Nat
  side : Side
  shares : Nat
  symbol : Bytes
  price : Rat
  attribution : Option Bytes
  deriving DecidableEq

structure OrderExecution where
  reference : Nat
  shares : Nat
  matchNumber : Nat
  explicitPriceAndPrintable : Option (Rat × Bool)
  deriving DecidableEq

structure Replacement where
  previous : Nat
  next : Nat
  shares : Nat
  price : Rat
  deriving DecidableEq

structure NonDisplayedTrade where
  shares : Nat
  symbol : Bytes
  price : Rat
  matchNumber : Nat
  deriving DecidableEq

structure CrossTrade where
  shares : Nat
  symbol : Bytes
  price : Rat
  matchNumber : Nat
  crossType : UInt8
  deriving DecidableEq

inductive OrderEvent
  | directory (directory : Directory)
  | add (order : AddOrder)
  | execute (execution : OrderExecution)
  | cancel (reference shares : Nat)
  | delete (reference : Nat)
  | replace (replacement : Replacement)
  | nonDisplayed (trade : NonDisplayedTrade)
  | cross (trade : CrossTrade)
  | brokenTrade (matchNumber : Nat)
  deriving DecidableEq

structure OrderMessage where
  header : Header
  event : OrderEvent
  deriving DecidableEq

private def wireByte (frame : Bytes) (offset : Nat) : UInt8 := frame[offset]?.getD 0

private def decodeSide (value : UInt8) : Option Side :=
  if value = ascii 'B' then some .buy
  else if value = ascii 'S' then some .sell
  else none

private def decodePrintable (value : UInt8) : Option Bool :=
  if value = ascii 'Y' then some true
  else if value = ascii 'N' then some false
  else none

def decodeOrderMessage (data : Bytes) : Decode OrderMessage :=
  if data.length < 11 then .malformed else
    let envelope := header data
    let tag := wireByte data 0
    let read := unsignedAt data
    let symbolAt := fun offset => withoutRightPadding (slice data offset 8)
    let price := fun offset => priceAt data offset 4 4
    let wrap := fun event => Decode.parsed (OrderMessage.mk envelope event)
    let reference := read 11 8
    if tag = ascii 'R' then
      if data.length = 39 then
        let b := wireByte data
        wrap (.directory ⟨symbolAt 11, b 19, b 20, read 21 4, b 25, b 26, slice data 27 2,
          b 29, b 30, b 31, b 32, b 33, read 34 4, b 38⟩)
      else .malformed
    else if tag = ascii 'A' ∨ tag = ascii 'F' then
      let attributed := tag == ascii 'F'
      if data.length = (if attributed then 40 else 36) then
        match decodeSide (wireByte data 19) with
        | some side => wrap (.add ⟨reference, side, read 20 4, symbolAt 24, price 32,
            if attributed then some (slice data 36 4) else none⟩)
        | none => .malformed
      else .malformed
    else if tag = ascii 'E' then
      if data.length = 31 then wrap (.execute ⟨reference, read 19 4, read 23 8, none⟩) else .malformed
    else if tag = ascii 'C' then
      if data.length = 36 then
        match decodePrintable (wireByte data 31) with
        | some printable => wrap (.execute ⟨reference, read 19 4, read 23 8, some (price 32, printable)⟩)
        | none => .malformed
      else .malformed
    else if tag = ascii 'X' then
      if data.length = 23 then wrap (.cancel reference (read 19 4)) else .malformed
    else if tag = ascii 'D' then
      if data.length = 19 then wrap (.delete reference) else .malformed
    else if tag = ascii 'U' then
      if data.length = 35 then wrap (.replace ⟨reference, read 19 8, read 27 4, price 31⟩) else .malformed
    else if tag = ascii 'P' then
      if data.length = 44 ∧ reference = 0 ∧ wireByte data 19 = ascii 'B' then
        wrap (.nonDisplayed ⟨read 20 4, symbolAt 24, price 32, read 36 8⟩)
      else .malformed
    else if tag = ascii 'Q' then
      if data.length = 40 then wrap (.cross ⟨read 11 8, symbolAt 19, price 27, read 31 8, wireByte data 39⟩)
      else .malformed
    else if tag = ascii 'B' then
      if data.length = 19 then wrap (.brokenTrade reference) else .malformed
    else .unrelated

end MarketMath.US.MarketData.ITCH
