import ReedConjecture.Certificate
namespace Reed.Lanes
def up (x i : Nat) := x/radix^i
def digit (x i : Nat) := up x i % radix

theorem digit_shift (x i : Nat) : digit x i = (x >>> (192*i)) % 2^192 := by
  simp only [digit,up,radix,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

theorem digit_and (x y i : Nat) : digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit_shift,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem radix_pos : 0 < radix := by decide +kernel

theorem ones_properties : ∀ i : Fin 156, digit ones i = 1 ∧
    (ones % radix^(i:Nat))*(radix-1) < radix^(i:Nat) := by
  set_option maxRecDepth 8192 in decide +kernel

theorem mask_digit {m : Nat} (hm : m < radix) (i : Fin 156) : digit (m*ones) i = m := by
  let d := radix^(i:Nat)
  have hd : 0 < d := Nat.pow_pos radix_pos
  obtain ⟨digit1,cap⟩ := ones_properties i
  have bound : m*(ones%d) < d := Nat.lt_of_le_of_lt (by
    rw [Nat.mul_comm]; apply Nat.mul_le_mul_left; omega) cap
  have eq : m*ones = m*(ones%d)+d*(m*(ones/d)) := by
    have := Nat.mod_add_div ones d
    calc
      _ = m*((ones%d)+d*(ones/d)) := by rw [this]
      _ = _ := by grind
  change (m*ones/d)%radix = _
  rw [eq,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt bound,Nat.zero_add,Nat.mul_mod]
  change (ones/d)%radix = 1 at digit1
  rw [digit1,Nat.mul_one,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hm]

theorem column_bound (p : Packed) (ok : p.valid = true) (i : Fin 156) :
    digit p.bits i < 2^p.width := by
  simp [Packed.valid] at ok
  obtain ⟨⟨hw,_⟩,bits⟩ := ok
  have hpow : 2^p.width ≤ radix := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have hpos : 0 < 2^p.width := Nat.two_pow_pos _
  have fact := congrArg (fun x => digit x i.val) bits
  change digit (p.bits &&& ((2^p.width-1)*ones)) i = digit p.bits i at fact
  rw [digit_and,mask_digit (by omega)] at fact
  have := Nat.and_le_right (n := digit p.bits i.val) (m := 2^p.width-1)
  omega

theorem up_rec (x i : Nat) : up x i = digit x i + radix*up x (i+1) := by
  unfold up digit
  simp only [up,Nat.pow_succ,← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div ..).symm

abbrev Terms := List (Packed × Int)

def sumI {A : Type} (ls : List A) (f : A → Int) : Int :=
  ls.foldr (fun a z => f a+z) 0

def evalStage (ts : Terms) (base : Nat) (i : Nat) : Int :=
  (base:Int)*(up ones i:Int) +
  sumI ts (fun (p,k) => k*((up p.bits i:Int)-(p.offset:Int)*(up ones i:Int)))

def linear (ts : Terms) (i : Nat) : Int :=
  sumI ts (fun (p,k) => k*p.integer i)

theorem integer_eq (p : Packed) (i : Nat) : p.integer i = (digit p.bits i:Int)-p.offset := by
  rw [digit_shift]; rfl

theorem stage_rec (ts : Terms) (base : Nat) (i : Fin 156) :
    evalStage ts base i = (base:Int)+linear ts i+(radix:Int)*evalStage ts base (i.val+1) := by
  have one := (ones_properties i).1
  have h := up_rec ones i
  rw [one] at h
  have ih' := congrArg (fun n : Nat => (n:Int)) h
  simp only [Int.natCast_add,Int.natCast_mul] at ih'
  induction ts with
  | nil => simp only [evalStage,linear,sumI,List.foldr_nil]; grind
  | cons t ts ih =>
    obtain ⟨p,k⟩ := t
    have hy := congrArg (fun n : Nat => (n:Int)) (up_rec p.bits i)
    simp only [Int.natCast_add,Int.natCast_mul] at hy
    simp only [evalStage,linear,sumI,List.foldr_cons,integer_eq] at ih ⊢
    grind

def amplitude (ts : Terms) := (ts.map (fun (p,k) => (2^p.width+p.offset)*k.natAbs)).sum

theorem linear_bound (ts : Terms) (valid : ∀ q ∈ ts, q.1.valid = true) (i : Fin 156) :
    (linear ts i).natAbs ≤ amplitude ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons q ts ih =>
    obtain ⟨p,k⟩ := q
    have hb := column_bound p (valid _ (.head _)) i
    have h := Int.natAbs_sub_le (digit p.bits i:Int) (p.offset:Int)
    have lim : (p.integer i).natAbs ≤ 2^p.width+p.offset := by rw [integer_eq]; omega
    have prod := Nat.mul_le_mul_left k.natAbs lim
    have tail := ih (fun q hq => valid q (.tail _ hq))
    calc
      _ ≤ (k*p.integer i).natAbs+(linear ts i).natAbs := Int.natAbs_add_le ..
      _ ≤ _ := by
        simp only [amplitude,List.map_cons,List.sum_cons,Int.natAbs_mul]
        rw [Nat.mul_comm (2^p.width+p.offset)]
        exact Nat.add_le_add prod tail

theorem int_digit (ts : Terms) (base : Nat)
    (bounds : ∀ i : Fin 156, 0 ≤ (base:Int)+linear ts i ∧ (base:Int)+linear ts i < radix)
    (i : Fin 156) :
    (evalStage ts base 0 / (radix:Int)^i.val) % radix = (base:Int)+linear ts i := by
  have stage (j : Nat) (hj : j ≤ 156) :
      evalStage ts base 0 / (radix:Int)^j = evalStage ts base j := by
    induction j with
    | zero => simp
    | succ j ih =>
      let ix : Fin 156 := ⟨j,by omega⟩
      have hh := stage_rec ts base ix
      have ⟨lo,hi⟩ := bounds ix
      rw [Int.pow_succ,← Int.ediv_ediv_of_nonneg (Int.pow_nonneg (by omega : (0:Int) ≤ (radix:Nat)))]
      rw [ih (by omega),hh,Int.add_mul_ediv_left _ _ (by decide : (radix:Int) ≠ 0)]
      rw [Int.ediv_eq_zero_of_lt lo hi,Int.zero_add]
  rw [stage i.val (by omega),stage_rec ts base i,Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (bounds i).1 (bounds i).2
end Reed.Lanes
