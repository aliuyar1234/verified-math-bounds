import CrossingLemma.DiskCert
namespace CrossingLemma.Disk

/-- Tables use 13 validity/port columns followed by six columns for each
arc type. The decoder guards every access, including out-of-domain requests. -/
def arcIndex (e : Arc) := (0xb80000000000000b0000000000000003dc000000000000358000000000000000730000000000000520000000000000005680000001880004e4000000080000000b50000002300000940000 >>> (5*(12*e.1+e.2))) % 32
def decodeArc (i : Nat) : Arc :=
  let v := (0x9b8b3635262509087a796a6914130403585748472b2a1b1a >>> (8*i)) % 256
  (v/16,v%16)

def encode : Atom → Nat
  | .valid => 0
  | .port i => 1+i
  | .multiple i => 7+i
  | .present e => 13+6*arcIndex e
  | .exterior e => 14+6*arcIndex e
  | .hits e n => 15+6*arcIndex e+n

def decode (i : Nat) : Atom :=
  if i = 0 then .valid else if i ≤ 6 then .port (i-1) else if i ≤ 12 then .multiple (i-7) else
  let k := i-13
  let e := decodeArc (k/6)
  match k%6 with | 0 => .present e | 1 => .exterior e | j+2 => .hits e j

structure Columns where
  width : Nat
  value : Nat

def Columns.get (c : Columns) (i : Nat) := (c.value >>> (c.width*i)) % (2^c.width)

def verifies (gs : List Group) (c : Columns) :=
  (List.range 157).all fun i => c.get i == column gs (decode i)

def cached (gs : List Group) (c : Columns) (key : Atom) : Nat :=
  let i := encode key
  if i < 157 && decode i == key then c.get i else column gs key

theorem cached_eq (gs : List Group) (data : Columns) (ok : verifies gs data = true) :
    cached gs data = column gs := by
  funext key; unfold cached; dsimp only
  split
  · rename_i h; simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    have H := eq_of_beq (List.all_eq_true.mp ok (encode key) (List.mem_range.mpr h.1))
    rwa [h.2] at H
  · rfl

def testCached (a b c : List Group) (A B C : Columns) (sh : Bool) (u v w : Nat) :=
  let r := liftColumns (cached a A) (cached b B) (cached c C) u v w
  (good (natLogic (cubeWidth u v w)) sh r &&& coverage r) == coverage r

theorem cache_certificate {a b c A B C sh u v w}
    (ha : verifies a A = true) (hb : verifies b B = true) (hc : verifies c C = true)
    (test : testCached a b c A B C sh u v w = true) : testCube a b c sh u v w = true := by
  unfold testCached at test; rw [cached_eq a A ha,cached_eq b B hb,cached_eq c C hc] at test; exact test

end CrossingLemma.Disk
