import CrossingLemma.DiskCore
namespace CrossingLemma.Disk

/-- Concatenation of fixed-width binary truth tables. -/
def blocks (stride : Nat) (val : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => (val x % (2^stride)) ||| (blocks stride val xs <<< stride)

theorem blocks_bit (stride : Nat) (f : α → Nat) (xs : List α) (i j : Nat)
    (hi : i < xs.length) (hj : j < stride) :
    (blocks stride f xs).testBit (i*stride+j) = (f xs[i]).testBit j := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [blocks,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,hj,Nat.not_le.mpr hj]
    | succ i =>
      have p : stride ≤ (i+1)*stride+j := by rw [Nat.succ_mul]; omega
      have e : (i+1)*stride+j-stride = i*stride+j := by rw [Nat.succ_mul]; omega
      simp only [blocks,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.not_lt.mpr p,decide_false,
        Bool.false_and,Nat.testBit_shiftLeft,ge_iff_le,p,decide_true,Bool.true_and,Bool.false_or,e]
      exact ih i (by simpa using hi)

/-- Doubling repeats a periodic truth table without enumerating its bits. -/
def repeat2 (base width : Nat) : Nat → Nat
  | 0 => base % (2^width)
  | d+1 => let x := repeat2 base width d; x ||| (x <<< (width*2^d))

theorem repeat2_small (base w d) : repeat2 base w d < 2^(w*2^d) := by
  induction d with
  | zero => simp only [repeat2,Nat.pow_zero,Nat.mul_one]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | succ d ih =>
    let W := w*2^d
    have e : w*2^(d+1) = W+W := by dsimp [W]; rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]
    rw [e,repeat2]
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.shiftLeft_eq,Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos W)

theorem repeat2_bit (base w d i j : Nat) (hi : i < 2^d) (hj : j < w) :
    (repeat2 base w d).testBit (i*w+j) = base.testBit j := by
  induction d generalizing i with
  | zero =>
    have : i = 0 := by simpa using Nat.le_of_lt_succ hi
    subst i; simp [repeat2,Nat.testBit_mod_two_pow,hj]
  | succ d ih =>
    let W := w*2^d
    have wp : 0 < w := by omega
    by_cases small : i < 2^d
    · have hlt : i*w+j < W := by
        have h := Nat.mul_le_mul_right w (show i+1 ≤ 2^d by omega)
        dsimp [W]; rw [Nat.succ_mul,Nat.mul_comm (2^d) w] at h; omega
      rw [repeat2,Nat.testBit_or,Nat.testBit_shiftLeft]; dsimp [W] at hlt
      simp [Nat.not_le.mpr hlt,ih i small]
    · have hle : W ≤ i*w+j := by
        have h := Nat.mul_le_mul_right w (show 2^d ≤ i by omega)
        dsimp [W]; rw [Nat.mul_comm w (2^d)]; omega
      have q : i-2^d < 2^d := by rw [Nat.pow_succ,Nat.mul_two] at hi; omega
      have e : i*w+j-W = (i-2^d)*w+j := by
        have t := Nat.mul_le_mul_right w (show 2^d ≤ i by omega)
        rw [Nat.sub_mul]; dsimp [W]; rw [Nat.mul_comm w (2^d)]; omega
      have zero := Nat.testBit_lt_two_pow (i := i*w+j) (Nat.lt_of_lt_of_le (repeat2_small base w d)
        (Nat.pow_le_pow_right (by decide) hle))
      change w*2^d ≤ i*w+j at hle
      simp only [repeat2,Nat.testBit_or,zero,Bool.false_or,Nat.testBit_shiftLeft,ge_iff_le,hle,decide_true,Bool.true_and]
      rw [e]; exact ih _ q

/-- Two inner dimensions have power-of-two widths. Missing list entries
are outside the represented domain and are ignored by the final mask. -/
def cubeWidth (u v w : Nat) := (2^u)*(2^v)*2^w

def boolWord (w : Nat) (b : Bool) := if b then 2^w-1 else 0

theorem boolWord_bit (w i : Nat) (hi : i < w) (b : Bool) : (boolWord w b).testBit i = b := by
  cases b <;> simp [boolWord,Nat.testBit_two_pow_sub_one,hi]

/-- Spread a small truth table by balanced binary concatenation. Evaluating a
long left or right fold would retain every large intermediate prefix. -/
def stretch (word stride : Nat) : Nat → Nat
  | 0 => boolWord stride (word.testBit 0)
  | d+1 =>
    let half := 2^d
    let lo := stretch (word % 2^half) stride d
    let hi := stretch (word >>> half) stride d
    lo ||| (hi <<< (stride*half))

theorem stretch_small (word s d) : stretch word s d < 2^(s*2^d) := by
  induction d generalizing word with
  | zero =>
    simp only [stretch,Nat.pow_zero,Nat.mul_one]
    unfold boolWord; split <;> have := Nat.two_pow_pos s <;> omega
  | succ d ih =>
    let W := s*2^d
    have e : s*2^(d+1) = W+W := by dsimp [W]; rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]
    rw [e,stretch]; apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le (ih _) (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.shiftLeft_eq,Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right (ih _) (Nat.two_pow_pos W)

theorem stretch_bit (word s d i j : Nat) (hi : i < 2^d) (hj : j < s) :
    (stretch word s d).testBit (i*s+j) = word.testBit i := by
  induction d generalizing word i with
  | zero =>
    have : i = 0 := by simpa using Nat.le_of_lt_succ hi
    subst i; simp only [stretch,Nat.zero_mul,Nat.zero_add,boolWord_bit _ _ hj]
  | succ d ih =>
    by_cases small : i < 2^d
    · have hlt : i*s+j < s*2^d := by
        have h := Nat.mul_le_mul_right s (show i+1 ≤ 2^d by omega)
        rw [Nat.succ_mul,Nat.mul_comm (2^d) s] at h; omega
      rw [stretch,Nat.testBit_or,Nat.testBit_shiftLeft]
      simp only [ge_iff_le,Nat.not_le.mpr hlt,decide_false,Bool.false_and,Bool.or_false,
        ih _ i small,Nat.testBit_mod_two_pow,small,decide_true,Bool.true_and]
    · have t := Nat.mul_le_mul_right s (show 2^d ≤ i by omega)
      have lead : s*2^d ≤ i*s+j := by rw [Nat.mul_comm s]; omega
      have q : i-2^d < 2^d := by rw [Nat.pow_succ,Nat.mul_two] at hi; omega
      have eq : i*s+j-s*2^d = (i-2^d)*s+j := by rw [Nat.sub_mul,Nat.mul_comm s (2^d)]; omega
      have zero := Nat.testBit_lt_two_pow (i := i*s+j) (Nat.lt_of_lt_of_le (stretch_small (word % 2^(2^d)) s d)
        (Nat.pow_le_pow_right (by decide) lead))
      rw [stretch,Nat.testBit_or,zero,Bool.false_or,Nat.testBit_shiftLeft]
      simp only [ge_iff_le,lead,decide_true,Bool.true_and,eq,ih _ _ q,Nat.testBit_shiftRight]
      congr 1; omega

private theorem stretch_const (b : Bool) (stride d : Nat) :
    stretch (boolWord (2^d) b) stride d = boolWord (stride*2^d) b := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases small : t < stride*2^d
  · have hs : 0 < stride := by
      by_cases h : stride = 0
      · simp [h] at small
      · omega
    have hi : t/stride < 2^d := (Nat.div_lt_iff_lt_mul hs).mpr (by rwa [Nat.mul_comm])
    have hj := Nat.mod_lt t hs
    have index : t/stride*stride+t%stride = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t stride
    have out := stretch_bit (boolWord (2^d) b) stride d (t/stride) (t%stride) hi hj
    rw [index,boolWord_bit _ _ hi] at out
    rw [out,boolWord_bit _ _ small]
  · have a := Nat.testBit_lt_two_pow (i := t) (Nat.lt_of_lt_of_le (stretch_small (boolWord (2^d) b) stride d)
      (Nat.pow_le_pow_right (by decide) (by omega)))
    cases b <;> simp [boolWord,Nat.testBit_two_pow_sub_one,small] at a ⊢ <;> assumption

/-- Constant subintervals terminate immediately. Slot profiles are ordered,
so most ranges in the binary tree are entirely true or entirely false. -/
def stretchRuns (word stride : Nat) : Nat → Nat
  | 0 => boolWord stride (word.testBit 0)
  | d+1 =>
    if word = 0 then 0 else if word = 2^(2^(d+1))-1 then 2^(stride*2^(d+1))-1 else
      let half := 2^d
      stretchRuns (word % 2^half) stride d ||| (stretchRuns (word >>> half) stride d <<< (stride*half))

theorem stretchRuns_eq (word stride d : Nat) : stretchRuns word stride d = stretch word stride d := by
  induction d generalizing word with
  | zero => rfl
  | succ d ih =>
    rw [stretchRuns]
    split
    · rename_i h; subst word; exact (stretch_const false stride (d+1)).symm
    · split
      · rename_i h; subst word; exact (stretch_const true stride (d+1)).symm
      · dsimp only; rw [ih,ih]; rfl

def column (gs : List Group) (a : Atom) := blocks 1 (fun g => boolWord 1 (readAtom g a)) gs

theorem column_bit (gs : List Group) (a : Atom) (i : Nat) (hi : i < gs.length) :
    (column gs a).testBit i = readAtom gs[i] a := by
  have h := blocks_bit 1 (fun g => boolWord 1 (readAtom g a)) gs i 0 hi (by decide)
  rw [boolWord_bit 1 0 (by decide)] at h; simpa only [column,Nat.mul_one,Nat.add_zero] using h

def liftColumns (a b c : Atom → Nat) (u v w : Nat) : Read Nat := fun i atom =>
  if i = 0 then repeat2 (a atom) (2^u) (v+w)
  else if i = 1 then repeat2 (stretchRuns (b atom) (2^u) v) (2^u*2^v) w
  else stretchRuns (c atom) (2^u*2^v) w

def cubeReader (a b c : List Group) (u v w : Nat) := liftColumns (column a) (column b) (column c) u v w

def address (u v i j k : Nat) := k*(2^u*2^v)+j*2^u+i

theorem address_low {u v i j : Nat} (hi : i < 2^u) (hj : j < 2^v) : j*2^u+i < 2^u*2^v := by
  have t := Nat.mul_le_mul_right (2^u) (show j+1 ≤ 2^v by omega)
  rw [Nat.succ_mul,Nat.mul_comm (2^v) (2^u)] at t; omega

theorem cubeReader_bit (a b c : List Group) (u v w i j k : Nat)
    (ia : i < a.length) (jb : j < b.length) (kc : k < c.length)
    (hi : i < 2^u) (hj : j < 2^v) (hk : k < 2^w) (d : Fin 3) (e : Atom) :
    (cubeReader a b c u v w d e).testBit (address u v i j k) = reader a[i] b[j] c[k] d e := by
  have bound := address_low hi hj
  have eb : address u v i j k = k*(2^u*2^v)+(j*2^u+i) := by unfold address; omega
  by_cases d0 : d=0
  · have ea : address u v i j k = (k*2^v+j)*2^u+i := by unfold address; grind
    have lim : k*2^v+j < 2^(v+w) := by rw [Nat.pow_add]; exact address_low hj hk
    simp only [cubeReader,liftColumns,reader,d0,ite_true,ea,repeat2_bit _ _ _ _ _ lim hi]
    exact column_bit a e i ia
  · by_cases d1 : d=1
    · subst d
      simp only [cubeReader,liftColumns,reader,show (1 : Fin 3) ≠ 0 by decide,ite_false,ite_true,eb,
        repeat2_bit _ _ _ _ _ hk bound,stretchRuns_eq,stretch_bit _ _ _ _ _ hj hi,column_bit _ _ _ jb]
    · simp only [cubeReader,liftColumns,reader,d0,d1,ite_false,eb,stretchRuns_eq,stretch_bit _ _ _ _ _ hk bound,column_bit _ _ _ kc]

theorem projection (width i : Nat) (h : i < width) :
    Morph (natLogic width) boolLogic (fun z => z.testBit i) := by
  constructor
  · simp [natLogic,boolLogic,Nat.testBit_two_pow_sub_one,h]
  · simp [natLogic,boolLogic]
  · exact fun a b => Nat.testBit_and a b i
  · exact fun a b => Nat.testBit_or a b i

end CrossingLemma.Disk
