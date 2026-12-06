import CoveringSystems.SavingPackedLanes

namespace CoveringSystems.SavingLedger.PackedLanes

/-- Copy the same selection of neighbours across a word of fixed-width fields.
The same route can therefore move a child key and all of its prices together. -/
structure Move where
  distance : Nat
  higher : Bool
  selector : Nat

def Move.apply (m : Move) (bits x : Nat) :=
  let step := bits*m.distance
  let other := if m.higher then x >>> step else x <<< step
  x ^^^ ((x ^^^ other) &&& m.selector)

def Move.source (m : Move) (bits i : Nat) :=
  if digit (2^bits) m.selector i = 0 then i
  else if m.higher then i+m.distance else i-m.distance

def Move.Valid (m : Move) (bits : Nat) :=
  ∀ i, digit (2^bits) m.selector i = 0 ∨
    (digit (2^bits) m.selector i = 2^bits-1 ∧ (m.higher = false → m.distance ≤ i))

private theorem xor_digit (bits x y i : Nat) :
    digit (2^bits) (x ^^^ y) i = digit (2^bits) x i ^^^ digit (2^bits) y i := by
  unfold digit
  rw [←Nat.pow_mul, ←Nat.shiftRight_eq_div_pow, ←Nat.shiftRight_eq_div_pow, ←Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

private theorem higher_field (bits x step i : Nat) :
    digit (2^bits) (x >>> (bits*step)) i = digit (2^bits) x (i+step) := by
  unfold digit
  rw [←Nat.pow_mul, ←Nat.pow_mul, ←Nat.shiftRight_eq_div_pow, ←Nat.shiftRight_eq_div_pow,
    ←Nat.shiftRight_add, Nat.mul_add, Nat.add_comm]

private theorem lower_field (bits x step i : Nat) (le : step ≤ i) :
    digit (2^bits) (x <<< (bits*step)) i = digit (2^bits) x (i-step) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [Nat.add_sub_cancel_left, digit, Nat.pow_add, Nat.shiftLeft_eq, Nat.pow_mul]
  rw [←Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (Nat.pow_pos (by decide)))]

theorem Move.field {bits : Nat} (m : Move) (ok : m.Valid bits) (x i : Nat) :
    digit (2^bits) (m.apply bits x) i = digit (2^bits) x (m.source bits i) := by
  unfold Move.apply Move.source
  rw [xor_digit, digit_and, xor_digit]
  rcases ok i with zero | ⟨full, bound⟩
  · simp [zero]
  · by_cases zero : digit (2^bits) m.selector i = 0
    · simp [zero]
    · rw [ite_eq_right zero, full, Nat.and_two_pow_sub_one_eq_mod]
      have small (y : Nat) : digit (2^bits) y i < 2^bits := Nat.mod_lt _ (Nat.pow_pos (by decide))
      rw [←xor_digit, Nat.mod_eq_of_lt (small _)]
      rw [xor_digit, ←Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      cases h : m.higher with
      | false => simpa only [Bool.false_eq_true, ite_false] using lower_field bits x m.distance i (bound h)
      | true => simpa only [ite_true] using higher_field bits x m.distance i

private theorem encode_lt {B : Nat} (n : Nat) (f : Nat → Nat)
    (bounds : ∀ i, i < n → f i < B) : encode B n f < B^n := by
  induction n generalizing f with
  | zero => simp [encode]
  | succ n ih =>
    have tail := ih (fun i => f (i+1)) (fun i hi => bounds (i+1) (by omega))
    have top := Nat.mul_le_mul_left B (show encode B n (fun i => f (i+1))+1 ≤ B^n from tail)
    have first := bounds 0 (by omega)
    rw [encode, Nat.pow_succ, Nat.mul_comm (B^n), Nat.mul_add, Nat.mul_one] at *
    omega

/-- A compact selector has one bit per destination. Leftward source addresses
are restricted to fields that have a neighbour at the stated distance. -/
def fromBits (bits count distance : Nat) (higher : Bool) (tag : Nat) : Move :=
  ⟨distance, higher, encode (2^bits) count (fun i =>
    if (higher || decide (distance ≤ i)) && tag.testBit i then 2^bits-1 else 0)⟩

theorem fromBits_valid (bits count distance : Nat) (higher : Bool) (tag : Nat) :
    (fromBits bits count distance higher tag).Valid bits := by
  let chosen (i : Nat) := (higher || decide (distance ≤ i)) && tag.testBit i
  let f (i : Nat) := if chosen i then 2^bits-1 else 0
  have B : 0 < 2^bits := Nat.pow_pos (by decide)
  have size (i : Nat) : f i < 2^bits := by dsimp only [f]; split <;> omega
  intro i
  change digit (2^bits) (encode (2^bits) count f) i = 0 ∨
    digit (2^bits) (encode (2^bits) count f) i = 2^bits-1 ∧ (higher = false → distance ≤ i)
  by_cases inside : i < count
  · rw [digit_encode B inside (fun j _ => size j)]
    by_cases active : chosen i = true
    · right
      refine ⟨by simp [f, active], ?_⟩
      intro low
      have use := (Bool.and_eq_true_iff.mp active).1
      simpa only [low, Bool.false_or, decide_eq_true_eq] using use
    · left; simp [f, active]
  · have limit := Nat.lt_of_lt_of_le (encode_lt count f (fun j _ => size j))
        (Nat.pow_le_pow_right (n:=2^bits) B (show count ≤ i by omega))
    left; simp only [digit, Nat.div_eq_of_lt limit, Nat.zero_mod]

def route (bits : Nat) (moves : List Move) (x : Nat) :=
  moves.foldl (fun w m => m.apply bits w) x

def sourceIndex (bits : Nat) (moves : List Move) (i : Nat) :=
  moves.foldr (fun m j => m.source bits j) i

theorem route_field {bits moves} (ok : ∀ m ∈ moves, Move.Valid m bits) (x i : Nat) :
    digit (2^bits) (route bits moves x) i = digit (2^bits) x (sourceIndex bits moves i) := by
  induction moves generalizing x with
  | nil => rfl
  | cons m ms ih =>
    change digit (2^bits) (route bits ms (m.apply bits x)) i = _
    rw [ih (fun t ht => ok t (List.mem_cons_of_mem _ ht)), m.field (ok m (by simp))]
    rfl

/-- Routing an identity field once determines the result for every price field.
A zero identity marks positions beyond the input bank. -/
theorem route_lookup {bits moves n} (ok : ∀ m ∈ moves, Move.Valid m bits)
    (room : n < 2^bits) (x i : Nat)
    (seen : 0 < digit (2^bits) (route bits moves (encode (2^bits) n (fun j => j+1))) i) :
    digit (2^bits) (route bits moves x) i =
      digit (2^bits) x (digit (2^bits) (route bits moves (encode (2^bits) n (fun j => j+1))) i - 1) := by
  rw [route_field ok] at seen
  rw [route_field ok, route_field ok]
  let k := sourceIndex bits moves i
  have B : 0 < 2^bits := Nat.pow_pos (by decide)
  have size (j : Nat) (hj : j < n) : j+1 < 2^bits := by omega
  by_cases inside : k < n
  · rw [digit_encode B inside size, Nat.add_sub_cancel]
  · have limit := Nat.lt_of_lt_of_le (encode_lt n (fun j => j+1) size)
        (Nat.pow_le_pow_right (n:=2^bits) B (show n ≤ k by omega))
    change 0 < digit (2^bits) (encode (2^bits) n (fun j => j+1)) k at seen
    simp only [digit, Nat.div_eq_of_lt limit, Nat.zero_mod] at seen
    omega

private theorem prefix_field {B n i : Nat} (x : Nat) (idx : i < n) :
    digit B (x % B^n) i = digit B x i := by
  have shift : n = i+((n-i-1)+1) := by omega
  unfold digit
  rw [show B^n = B^i*(B^(n-i-1)*B) by conv => lhs; rw [shift, Nat.pow_add, Nat.pow_succ],
    Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod]

theorem repunit_identity {B : Nat} (positive : 0 < B) (n : Nat) :
    encode B n (fun _ => 1)*(B-1)+1 = B^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (B^n), ←ih, Nat.mul_add, Nat.mul_one]
    omega

def units (bits count : Nat) := ((2^bits)^count-1)/(2^bits-1)

theorem units_eq {bits : Nat} (nonzero : 0 < bits) (count : Nat) :
    units bits count = encode (2^bits) count (fun _ => 1) := by
  have large := Nat.one_lt_two_pow (n:=bits) (by omega)
  unfold units
  rw [←repunit_identity (Nat.pow_pos (by decide)) count, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

/-- A mask built with any expansion algorithm can be used after testing the
routed identities. Only the lowest bit of each expanded field is read. -/
def fromExpanded (bits count distance : Nat) (higher : Bool) (expanded : Nat) : Move :=
  ⟨distance, higher, (2^bits-1)*(expanded &&& units bits count)⟩

theorem fromExpanded_valid {bits : Nat} (positive : 0 < bits) (count distance : Nat) (higher : Bool)
    (expanded : Nat) (edge : higher = true ∨ expanded % (2^bits)^distance = 0) :
    (fromExpanded bits count distance higher expanded).Valid bits := by
  let B := 2^bits
  let f := fun i => digit B expanded i &&& 1
  have bp : 0 < B := Nat.pow_pos (by decide)
  have large : 1 < B := Nat.one_lt_two_pow (n:=bits) (by omega)
  have small (i : Nat) : f i ≤ 1 := Nat.and_le_right ..
  have ub : units bits count < B^count := by
    rw [units_eq positive]; exact encode_lt count _ (fun _ _ => large)
  have rep : encode B count f = expanded &&& units bits count := by
    have old := encode_digits (x:=expanded &&& units bits count) bp (Nat.lt_of_le_of_lt Nat.and_le_right ub)
    refine (encode_eq B count ?_).trans old
    intro i hi
    change digit (2^bits) expanded i &&& 1 = digit (2^bits) (expanded &&& units bits count) i
    rw [digit_and, units_eq positive, digit_encode (Nat.pow_pos (by decide)) hi (fun _ _ => large)]
  have full : (fromExpanded bits count distance higher expanded).selector =
      encode B count (fun i => (B-1)*f i) := by
    rw [encode_mul, rep]; rfl
  have bounds (i : Nat) : (B-1)*f i < B := by
    rcases (show f i = 0 ∨ f i = 1 by have := small i; omega) with hz|ho
    · simp [hz, bp]
    · rw [ho, Nat.mul_one]; omega
  intro i
  rw [full]
  by_cases inside : i < count
  · rw [digit_encode bp inside (fun j _ => bounds j)]
    by_cases zero : f i = 0
    · exact Or.inl (by simp [zero])
    · have one : f i=1 := by have := small i; omega
      refine Or.inr ⟨by simp [one,B],?_⟩
      intro dir
      change higher=false at dir
      by_cases good : distance ≤ i
      · exact good
      · have clean := edge.resolve_left (by simp [dir])
        have no := prefix_field (B:=B) expanded (show i<distance by omega)
        change expanded%B^distance = 0 at clean
        rw [clean] at no
        have empty : digit B 0 i=0 := by simp [digit]
        have absent : f i=0 := by unfold f; rw [←no, empty, Nat.zero_and]
        contradiction
  · have limit := Nat.lt_of_lt_of_le (encode_lt count _ (fun j _ => bounds j))
       (Nat.pow_le_pow_right (n:=B) bp (show count≤i by omega))
    left
    change (encode B count (fun i => (B-1)*f i))/B^i%B=0
    rw [Nat.div_eq_of_lt limit, Nat.zero_mod]

theorem checked_lookup {bits moves n count expected} (ok : ∀ m ∈ moves, Move.Valid m bits)
    (room : n < 2^bits)
    (receipt : route bits moves (encode (2^bits) n (fun j => j+1)) % (2^bits)^count = expected)
    (x i : Nat) (inside : i < count) (positive : 0 < digit (2^bits) expected i) :
    digit (2^bits) (route bits moves x) i = digit (2^bits) x (digit (2^bits) expected i-1) := by
  rw [←receipt, prefix_field _ inside] at positive ⊢
  exact route_lookup ok room x i positive

end CoveringSystems.SavingLedger.PackedLanes
