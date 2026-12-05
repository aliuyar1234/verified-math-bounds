import Init

namespace CrossingLemma

abbrev Q := Rat

def total (xs : List α) (f : α → Q) : Q := (xs.map f).sum

@[simp] theorem total_nil (f : α → Q) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Q) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_congr (xs : List α) {f g : α → Q} (h : ∀ i ∈ xs, f i = g i) :
    total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons]; rw [h x (by simp), ih (by grind)]

theorem total_mono (xs : List α) {f g : α → Q} (h : ∀ i ∈ xs, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih => have := h x (by simp); have := ih (by grind); simp only [total_cons]; grind

theorem total_linear (xs : List α) (a b : Q) (f g : α → Q) :
    total xs (fun x => a*f x + b*g x) = a*total xs f + b*total xs g := by
  induction xs with | nil => simp [Rat.zero_add] | cons x xs ih => simp only [total_cons]; rw [ih]; grind

theorem total_const (xs : List α) (a : Q) : total xs (fun _ => a) = xs.length*a := by
  induction xs with | nil => simp | cons x xs ih => simp only [total_cons, List.length_cons]; rw [ih]; grind

theorem total_nonneg (xs : List α) {f : α → Q} (h : ∀ i ∈ xs, 0 ≤ f i) : 0 ≤ total xs f := by
  have := total_mono xs (f := fun _ => 0) h
  rw [total_const] at this; simpa using this

def choose : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

def anchored (a b d : Q) := (a*d-b)/d^3
def optimum (a b : Q) := 3*b/(2*a)
def cubic (a b : Q) := 4*a^3/(27*b^2)

theorem anchored_optimum {a b : Q} (ha : 0 < a) (hb : 0 < b) :
    anchored a b (optimum a b) = cubic a b := by
  unfold anchored optimum cubic
  have h₁ : 2*a ≠ 0 := by grind
  have h₂ : b^2 ≠ 0 := by have := Rat.pow_pos (n := 2) hb; grind
  have h₃ : 3*b/(2*a) ≠ 0 := by have := Rat.div_mul_cancel (a := 3*b) h₁; grind
  have h₄ : (3*b/(2*a))^3 ≠ 0 := by intro h; grind
  grind

theorem anchored_le_cubic {a b d : Q} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    anchored a b d ≤ cubic a b := by
  have sq : 0 ≤ (2*a*d-3*b)*(2*a*d-3*b) := by
    rcases (Rat.le_total (a := 0) (b := 2*a*d-3*b)) with h|h
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -(2*a*d-3*b) := by grind
      have := Rat.mul_nonneg h' h'; grind
  have ad := Rat.mul_pos ha hd
  have t := Rat.mul_nonneg sq (show 0 ≤ a*d+3*b by grind)
  have db := Rat.pow_pos (n := 2) hb
  have dd := Rat.pow_pos (n := 3) hd
  apply Rat.le_of_mul_le_mul_right (c := (27*b^2)*d^3) _ (Rat.mul_pos (by grind) dd)
  unfold anchored cubic
  have := Rat.div_mul_cancel (a := a*d-b) (show d^3 ≠ 0 by grind)
  have := Rat.div_mul_cancel (a := 4*a^3) (show 27*b^2 ≠ 0 by grind)
  have eq : cubic a b * (27*b^2*d^3) - anchored a b d * (27*b^2*d^3) =
      (2*a*d-3*b)*(2*a*d-3*b)*(a*d+3*b) := by unfold cubic anchored; grind
  unfold cubic anchored at eq
  grind only

structure Interval where
  lo : Q
  hi : Q
  deriving Repr

def Interval.encloses (i : Interval) (v : Q) : Prop := 0 ≤ i.lo ∧ i.lo ≤ v ∧ v ≤ i.hi

def roundedProduct (s : Nat) (i j : Interval) : Interval :=
  ⟨max 0 (((i.lo*j.lo*s).floor : Q)/s), ((i.hi*j.hi*s).ceil : Q)/s⟩

theorem roundedProduct_sound {s : Nat} (hs : 0 < s) {i j : Interval} {x y : Q}
    (hx : i.encloses x) (hy : j.encloses y) : (roundedProduct s i j).encloses (x*y) := by
  obtain ⟨hil,hix,hxi⟩ := hx
  obtain ⟨hjl,hjy,hyj⟩ := hy
  have sp : 0 < (s : Q) := by exact_mod_cast hs
  have sn : (s : Q) ≠ 0 := by grind
  have xl := Rat.mul_le_mul_of_nonneg_right hix hjl
  have yl := Rat.mul_le_mul_of_nonneg_left hjy (show 0 ≤ x by grind)
  have xu := Rat.mul_le_mul_of_nonneg_right hxi (show 0 ≤ y by grind)
  have yu := Rat.mul_le_mul_of_nonneg_left hyj (show 0 ≤ i.hi by grind)
  have fl := Rat.floor_le (i.lo*j.lo*s)
  have ce := Rat.le_ceil (x := i.hi*j.hi*s)
  have inn := Rat.mul_nonneg (Rat.mul_nonneg hil hjl) (Rat.le_of_lt sp)
  have l := Rat.div_mul_cancel (a := ((i.lo*j.lo*s).floor : Q)) sn
  have u := Rat.div_mul_cancel (a := ((i.hi*j.hi*s).ceil : Q)) sn
  have hl := Rat.mul_le_mul_of_nonneg_right (show i.lo*j.lo ≤ x*y by grind) (Rat.le_of_lt sp)
  have hu := Rat.mul_le_mul_of_nonneg_right (show x*y ≤ i.hi*j.hi by grind) (Rat.le_of_lt sp)
  unfold Interval.encloses roundedProduct
  have hn := Rat.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ y by grind)
  have hlo := Rat.le_of_mul_le_mul_right (a := ((i.lo*j.lo*s).floor : Q)/s) (b := x*y) (by grind) sp
  have hhi := Rat.le_of_mul_le_mul_right (a := x*y) (b := ((i.hi*j.hi*s).ceil : Q)/s) (by grind) sp
  grind

/-- Binary exponentiation with one outward rounding at each multiplication. -/
def bounded_power (s : Nat) (b : Q) (k : Nat) : Interval :=
  if h : k = 0 then ⟨1,1⟩ else
    let i := bounded_power s b (k/2)
    let square := roundedProduct s i i
    if k%2 = 0 then square else roundedProduct s square ⟨b,b⟩
termination_by k

theorem bounded_power_sound {s : Nat} (hs : 0 < s) {b : Q} (hb : 0 ≤ b) (k : Nat) :
    (bounded_power s b k).encloses (b^k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [bounded_power]
    split
    · rename_i h; subst k; simp [Interval.encloses]; decide
    · rename_i h
      have prev :=  ih (k/2) (by omega)
      have sq := roundedProduct_sound hs prev prev
      have hp (n : Nat) : b^(n+n) = b^n*b^n  := by
        induction n with
        | zero => simp [Rat.pow_zero, Rat.mul_one]
        | succ n ih =>
          rw [show n+1+(n+1) = (n+n+1)+1 by omega, Rat.pow_succ, Rat.pow_succ, ih, Rat.pow_succ]
          grind
      split
      · rename_i he; have hk : k = k/2+k/2 := by omega
        have e : b^k = b^(k/2)*b^(k/2) := by conv => lhs; rw [hk, hp]
        rwa [e]
      · rename_i ho; have hk : k = (k/2+k/2)+1 := by omega
        have last := roundedProduct_sound hs sq (i := _) (j := ⟨b,b⟩) (y := b) ⟨hb,Rat.le_refl,Rat.le_refl⟩
        have e : b^k = b^(k/2)*b^(k/2)*b := by conv => lhs; rw [hk, Rat.pow_succ, hp]
        rwa [e]
end CrossingLemma
