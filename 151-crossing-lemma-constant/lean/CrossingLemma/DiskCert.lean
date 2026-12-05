import CrossingLemma.DiskBits
namespace CrossingLemma.Disk

def coverage (r : Read Nat) := (r 0 .valid) &&& (r 1 .valid) &&& (r 2 .valid)

def testCube (a b c : List Group) (sh : Bool) (u v w : Nat) :=
  let r := cubeReader a b c u v w
  (good (natLogic (cubeWidth u v w)) sh r &&& coverage r) == coverage r

theorem testCube_sound {a b c : List Group} {sh u v w}
    (checked : testCube a b c sh u v w = true)
    (bounds : a.length ≤ 2^u ∧ b.length ≤ 2^v ∧ c.length ≤ 2^w)
    {x y z} (hx : x ∈ a) (hy : y ∈ b) (hz : z ∈ c) : good boolLogic sh (reader x y z) = true := by
  obtain ⟨i,ia,rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j,jb,rfl⟩ := List.getElem_of_mem hy
  obtain ⟨k,kc,rfl⟩ := List.getElem_of_mem hz
  have bi := Nat.lt_of_lt_of_le ia bounds.1
  have bj := Nat.lt_of_lt_of_le jb bounds.2.1
  have bk := Nat.lt_of_lt_of_le kc bounds.2.2
  let addr := address u v i j k
  let width := cubeWidth u v w
  let r := cubeReader a b c u v w
  have bound : addr < width := by
    have tmp := address_low (u := u+v) (v := w) (i := j*2^u+i) (j := k)
      (by rw [Nat.pow_add]; exact address_low bi bj) bk
    dsimp [addr,width,address,cubeWidth]; rw [Nat.pow_add] at tmp; omega
  have bit (d e) : (r d e).testBit addr = reader a[i] b[j] c[k] d e :=
    cubeReader_bit a b c u v w i j k ia jb kc bi bj bk d e
  have cov : (coverage r).testBit addr = true := by simp [coverage,Nat.testBit_and,bit,reader,readAtom]
  have equals : good (natLogic width) sh r &&& coverage r = coverage r := eq_of_beq checked
  have val := congrArg (fun m : Nat => m.testBit addr) equals
  simp only [Nat.testBit_and,cov,Bool.and_true] at val
  have commuting := (projection width addr bound).map_good sh r
  simp only [bit] at commuting; rw [← commuting]; exact val
end CrossingLemma.Disk
