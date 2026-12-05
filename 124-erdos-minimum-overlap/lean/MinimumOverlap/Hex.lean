import Lean

namespace MinimumOverlap.Certificate

/-- Read long hexadecimal data in balanced blocks before constructing a kernel numeral. -/
private def readHex (s : String) : Option Nat := do
  let mut blocks : Array Nat := #[]
  let mut acc := 0
  let mut len := 0
  let padding := (12 - s.utf8ByteSize % 12) % 12
  len := padding
  for c in s.toSlice do
    let n := c.toNat
    let v ← if 48 ≤ n && n ≤ 57 then some (n-48)
      else if 97 ≤ n && n ≤ 102 then some (n-87) else none
    acc := acc*16+v
    len := len+1
    if len = 12 then
      blocks := blocks.push acc
      acc := 0
      len := 0
  let chunks := 2 ^ (Nat.log2 (blocks.size-1) + 1)
  let rec combine : Nat → Nat → Nat → Nat
    | 0, i, _ => blocks[i]?.getD 0
    | k+1, i, stride =>
      let h := stride / 2
      (combine k i h <<< (48*h)) + combine k (i+h) h
  let total := combine (Nat.log2 chunks) 0 chunks
  return total >>> (48 * (chunks - blocks.size))

elab "hexNat% " s:str : term => do
  let some v := readHex s.getString | throwErrorAt s "invalid hexadecimal numeral"
  return Lean.mkNatLit v

end MinimumOverlap.Certificate
