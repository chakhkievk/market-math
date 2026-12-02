import Mathlib.Algebra.Order.Ring.Unbundled.Rat

namespace MarketMath.Wire

abbrev Bytes := List UInt8

def ascii (character : Char) : UInt8 := UInt8.ofNat character.toNat

def text (value : String) : Bytes := value.toList.map ascii

def has (bytes : Bytes) (offset : Nat) (character : Char) : Bool :=
  bytes[offset]? == some (ascii character)

def utcSeconds (nanoseconds : Nat) : Rat := (nanoseconds : Rat) / 1000000000

def slice (bytes : Bytes) (offset width : Nat) : Bytes :=
  (bytes.drop offset).take width

/-- Consumers that require fixed-width fields first validate their envelope. -/
def unsigned (bytes : Bytes) : Nat := bytes.foldl (fun value byte => 256 * value + byte.toNat) 0

def unsignedAt (bytes : Bytes) (offset width : Nat) : Nat :=
  unsigned (slice bytes offset width)

def signedAt (bytes : Bytes) (offset width : Nat) : Int :=
  let value := unsignedAt bytes offset width
  let modulus : Nat := 256 ^ width
  if modulus / 2 ≤ value then (value : Int) - (modulus : Int) else (value : Int)

def withoutRightPadding (bytes : Bytes) : Bytes :=
  (bytes.reverse.dropWhile (· == ascii ' ')).reverse

/-- An unsupported tag has no effect in a projection. A malformed message
with a recognized tag interrupts that projection. -/
inductive Decode (Payload : Type*)
  | unrelated
  | malformed
  | parsed (payload : Payload)
  deriving DecidableEq, BEq

end MarketMath.Wire
