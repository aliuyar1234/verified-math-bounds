import CoveringSystems.SavingPackedRoute

namespace CoveringSystems.SavingLedger.PackedLanes.Arithmetic

/-- A word can hold one bounded number per row of a numerical certificate. -/
abbrev pack (bits n : Nat) (f : Nat → Nat) := encode (2^bits) n f

private theorem pack_lt {bits : Nat} (n : Nat) (f : Nat → Nat)
    (bounds : ∀ i, i<n → f i<2^bits) : pack bits n f < (2^bits)^n := by
  induction n generalizing f with
  | zero => simp [pack, encode]
  | succ n ih =>
    have tail := ih (fun i => f (i+1)) (fun i hi => bounds (i+1) (by omega))
    have upper := Nat.mul_le_mul_left (2^bits) (show pack bits n (fun i => f (i+1))+1 ≤ (2^bits)^n from tail)
    have first := bounds 0 (by omega)
    change f 0+2^bits*pack bits n (fun i => f (i+1)) < (2^bits)^(n+1)
    rw [Nat.pow_succ, Nat.mul_comm ((2^bits)^n)]
    rw [Nat.mul_add, Nat.mul_one] at upper
    omega

private theorem pack_zero (bits n : Nat) : pack bits n (fun _ => 0) = 0 := by
  simpa only [Nat.zero_mul] using encode_mul (2^bits) n 0 (fun _ => 0)

/-- Apply an AND to every field using a single operation on the packed words. -/
theorem and_pack {bits n f g} (l : ∀ i, i<n → f i<2^bits) (r : ∀ i, i<n → g i<2^bits) :
    (pack bits n f &&& pack bits n g) = pack bits n (fun i => f i &&& g i) := by
  let x := pack bits n f &&& pack bits n g
  have short : x < (2^bits)^n := Nat.lt_of_le_of_lt Nat.and_le_left (pack_lt n f l)
  change x = _
  rw [←encode_digits (n:=n) (Nat.two_pow_pos bits) short]
  apply encode_eq
  intro i hi
  simp only [x, digit_and, digit_encode (Nat.two_pow_pos bits) hi l, digit_encode (Nat.two_pow_pos bits) hi r]

/-- The mask removes bits shifted into the top of a field from the following field. -/
def slice (bits n lo width x : Nat) := (x >>> lo) &&& ((2^width-1)*units bits n)

private theorem units_pack {bits : Nat} (pos : 0<bits) (n : Nat) :
    units bits n = pack bits n (fun _ => 1) := by
  have fact : ∀ m, pack bits m (fun _ => 1)*(2^bits-1)+1=(2^bits)^m := by
    intro m; induction m with
    | zero => simp [pack, encode]
    | succ m ih =>
      change (1+2^bits*pack bits m (fun _ => 1))*(2^bits-1)+1 = _
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm ((2^bits)^m), ←ih, Nat.mul_add, Nat.mul_one]
      have := Nat.two_pow_pos bits; omega
  have large := Nat.one_lt_two_pow (n:=bits) (by omega)
  unfold units; rw [←fact, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

private theorem word_bit {bits : Nat} (x i j : Nat) (bound : j<bits) :
    (digit (2^bits) x i).testBit j = x.testBit (bits*i+j) := by
  simp only [digit, ←Nat.pow_mul, Nat.testBit_mod_two_pow, decide_eq_true bound, Bool.true_and,
    Nat.testBit_div_two_pow, Nat.add_comm j]

theorem slice_pack {bits n f lo width} (pos : 0<bits) (fit : lo+width≤bits) (bounds : ∀ i, i<n → f i<2^bits) :
    slice bits n lo width (pack bits n f) = pack bits n (fun i => (f i >>> lo) % 2^width) := by
  let v := slice bits n lo width (pack bits n f)
  have cap := Nat.pow_le_pow_right (n:=2) (by decide) (show width≤bits by omega)
  have mask : (2^width-1)*units bits n = pack bits n (fun _ => 2^width-1) := by
    rw [units_pack pos, ←encode_mul]; simp
  have validMask (i : Nat) (_ : i<n) : 2^width-1 < 2^bits := by have := Nat.two_pow_pos width; omega
  have small : v < (2^bits)^n := by
    unfold v slice; rw [mask]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (pack_lt n _ validMask)
  change v = _
  rw [←encode_digits (n:=n) (Nat.two_pow_pos bits) small]
  apply encode_eq; intro i hi
  unfold v slice
  rw [digit_and,mask,digit_encode (Nat.two_pow_pos bits) hi validMask, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_mod_two_pow]
  by_cases inside : j<width
  · simp only [decide_eq_true inside, Bool.true_and]
    rw [word_bit _ _ _ (by omega), Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      ←digit_encode (Nat.two_pow_pos bits) hi bounds, word_bit _ _ _ (by omega)]
    congr 1; omega
  · simp [inside]

/-- Keep each price precisely on the rows whose one-bit field is set. -/
def masked (bits marks x : Nat) := ((2^bits-1)*marks) &&& x

theorem masked_pack {bits n f} {g : Nat → Bool} (bounds : ∀ i, i<n → f i<2^bits) :
    masked bits (pack bits n (fun i => if g i then 1 else 0)) (pack bits n f) =
      pack bits n (fun i => if g i then f i else 0) := by
  unfold masked
  rw [←encode_mul]
  have maskBound (i : Nat) (_ : i<n) : (2^bits-1)*(if g i then 1 else 0) < 2^bits := by
    have := Nat.two_pow_pos bits
    split <;> simp_all <;> omega
  rw [and_pack maskBound bounds]
  apply encode_eq; intro i hi
  by_cases hit : g i
  · simp only [hit, ite_true, Nat.mul_one, Nat.and_comm (2^bits-1), Nat.and_two_pow_sub_one_of_lt_two_pow (bounds i hi)]
  · simp [hit]

/-- A guard in each field pays for the subtraction even on rows where x < y. -/
def guarded (b n x y : Nat) := units (b+1) n * 2^b+x-y

theorem guarded_pack {b n f g} (_l : ∀ i, i<n → f i<2^b) (r : ∀ i, i<n → g i<2^b) :
    guarded b n (pack (b+1) n f) (pack (b+1) n g) = pack (b+1) n (fun i => 2^b+f i-g i) := by
  have d : pack (b+1) n (fun i => 2^b+f i-g i) + pack (b+1) n g =
      units (b+1) n * 2^b + pack (b+1) n f := by
    rw [Nat.mul_comm (units ..), units_pack (by omega), ←encode_mul, ←encode_add, ←encode_add]
    apply encode_eq; intro i hi; have := r i hi; simp only [Nat.mul_one]; omega
  unfold guarded; omega

private theorem guard_bound {b n : Nat} {f g : Nat → Nat} (l : ∀ i, i<n → f i<2^b) (_r : ∀ i, i<n → g i<2^b) :
    ∀ i, i<n → 2^b+f i-g i < 2^(b+1) := by
  intro i hi; have := l i hi; rw [Nat.pow_succ]; omega

def ge (b n x y : Nat) := slice (b+1) n b 1 (guarded b n x y)

theorem ge_pack {b n f g} (l : ∀ i, i<n → f i<2^b) (r : ∀ i, i<n → g i<2^b) :
    ge b n (pack (b+1) n f) (pack (b+1) n g) = pack (b+1) n (fun i => if g i ≤ f i then 1 else 0) := by
  unfold ge; rw [guarded_pack l r,slice_pack (by omega) (by omega) (guard_bound l r)]
  apply encode_eq; intro i hi
  have lf:=l i hi; have rg:=r i hi; have pos:=Nat.two_pow_pos b
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  split
  · rename_i ord; have top : 2^b+f i-g i=2^b*1+(f i-g i) := by omega
    rw [top, Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  · rename_i ord; rw [Nat.div_eq_of_lt (by omega),Nat.zero_mod]

/-- The guarded difference, with its sign bit removed, is the ordinary
truncated difference whenever the comparison selected that row. -/
def sub (b n x y : Nat) := masked (b+1) (ge b n x y) (slice (b+1) n 0 b (guarded b n x y))

theorem sub_pack {b n f g} (l : ∀ i, i<n → f i<2^b) (r : ∀ i, i<n → g i<2^b) :
    sub b n (pack (b+1) n f) (pack (b+1) n g) = pack (b+1) n (fun i => f i-g i) := by
  unfold sub; rw [ge_pack l r,guarded_pack l r,slice_pack (by omega) (by omega) (guard_bound l r)]
  have low (i : Nat) (_ : i<n) : ((2^b+f i-g i) >>> 0) % 2^b < 2^(b+1) := by
    have := Nat.mod_lt ((2^b+f i-g i) >>> 0) (Nat.two_pow_pos b)
    have := Nat.two_pow_pos b; rw [Nat.pow_succ]; omega
  have am := masked_pack (g:=fun i => decide (g i ≤ f i)) low
  simp only [decide_eq_true_eq] at am
  rw [am]; apply encode_eq; intro i hi
  have lf:=l i hi; have rg:=r i hi
  split
  · rename_i yes; rw [Nat.shiftRight_zero,show 2^b+f i-g i=2^b+(f i-g i) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · omega

/-- Binary multiplication of the coefficient and price on every row.
The product is accumulated by shifts and whole-field masks. -/
def multiply (bits n x y : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => multiply bits n x y k + 2^k*masked bits (slice bits n k 1 x) y

theorem multiply_pack {bits n f g} (pos : 0<bits) (lf : ∀ i, i<n → f i<2^bits)
    (rg : ∀ i, i<n → g i<2^bits) (k : Nat) (room : k≤bits) :
    multiply bits n (pack bits n f) (pack bits n g) k = pack bits n (fun i => f i % 2^k*g i) := by
  induction k with
  | zero => simp only [multiply,Nat.pow_zero,Nat.mod_one,Nat.zero_mul,pack_zero]
  | succ k ih =>
    rw [multiply, ih (by omega), slice_pack pos (by omega) lf]
    have bit (i : Nat) : (f i >>> k) % 2^1 = (if (f i).testBit k then 1 else 0) := by
      rw [Nat.shiftRight_eq_div_pow,Nat.pow_one,Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.mod_lt (f i / 2^k) (by decide : 0<2); split <;> simp_all <;> omega
    have same := funext bit
    rw [same, masked_pack rg, ←encode_mul, ←encode_add]
    apply encode_eq; intro i hi
    have H := Nat.mod_add_div (f i % 2^(k+1)) (2^k)
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at H
    have E := bit i
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_one] at E
    rw [E] at H
    by_cases active : (f i).testBit k = true
    · simp only [active, ite_true, Nat.mul_one] at H ⊢
      rw [Nat.pow_succ,←H,Nat.add_mul]
    · simp [active] at H ⊢
      rw [Nat.pow_succ,←H]

private theorem subtract {bits n f g} (le : ∀ i, i<n → g i≤f i) :
    pack bits n f-pack bits n g=pack bits n (fun i => f i-g i) := by
  have d : pack bits n (fun i => f i-g i)+pack bits n g = pack bits n f := by
    rw [←encode_add]; exact encode_eq _ _ (fun i hi => Nat.sub_add_cancel (le i hi))
  omega

private def scalarDivide (d : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => if d*2^k≤x then 2^k+scalarDivide d k (x-d*2^k) else scalarDivide d k x

private theorem scalar_quotient {d : Nat} (positive : 0<d) (k x : Nat) (room : x<d*2^k) :
    scalarDivide d k x = x/d := by
  induction k generalizing x with
  | zero => rw [Nat.pow_zero,Nat.mul_one] at room; exact (Nat.div_eq_of_lt room).symm
  | succ k ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc] at room
    unfold scalarDivide; split
    · rename_i hit
      rw [ih _ (by omega)]
      have add := Nat.add_mul_div_left (x-d*2^k) (2^k) positive
      rw [Nat.sub_add_cancel hit] at add
      omega
    · exact ih x (by omega)

/-- Restoring binary division on all rows, with a different positive divisor
in each field. At most k quotient bits are requested. -/
def divide (b n den : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x =>
    let scaled := 2^k*den
    let marks := ge b n x scaled
    let rem := x-masked (b+1) marks scaled
    2^k*marks+divide b n den k rem

private theorem divide_scalar {b n : Nat} {d : Nat → Nat} (k : Nat)
    (fits : ∀ i, i<n → ∀ j, j<k → d i*2^j<2^b) (f : Nat → Nat) (bound : ∀ i, i<n → f i<2^b) :
    divide b n (pack (b+1) n d) k (pack (b+1) n f) = pack (b+1) n (fun i => scalarDivide (d i) k (f i)) := by
  induction k generalizing f with
  | zero => exact (pack_zero (b+1) n).symm
  | succ k ih =>
    let u := fun i => 2^k*d i
    let used := fun i => decide (u i≤f i)
    let part := fun i => if used i then u i else 0
    have small (i : Nat) (hi : i<n) : u i<2^b := by dsimp only [u]; rw [Nat.mul_comm]; exact fits i hi k (by omega)
    have fitsField (i : Nat) (hi : i<n) : u i<2^(b+1) := Nat.lt_of_lt_of_le (small i hi)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have legal (i : Nat) (_ : i<n) : part i≤f i := by unfold part used; split <;> simp_all
    have flags : ge b n (pack (b+1) n f) (pack (b+1) n u) = pack (b+1) n (fun i => if used i then 1 else 0) := by
      simpa only [used,decide_eq_true_eq] using ge_pack bound small
    rw [divide,←encode_mul]
    change 2^k*ge b n (pack (b+1) n f) (pack (b+1) n u)+divide b n (pack (b+1) n d) k
      (pack (b+1) n f-masked (b+1) (ge b n (pack (b+1) n f) (pack (b+1) n u)) (pack (b+1) n u)) = _
    rw [flags,masked_pack fitsField]
    change 2^k*pack (b+1) n (fun i => if used i then 1 else 0)+divide b n (pack (b+1) n d) k
      (pack (b+1) n f-pack (b+1) n part) = _
    rw [subtract legal, ih (fun i hi j hj => fits i hi j (by omega)) _ (fun i hi => Nat.lt_of_le_of_lt (Nat.sub_le ..) (bound i hi)),←encode_mul,←encode_add]
    apply encode_eq; intro i _
    simp only [part,used,u,decide_eq_true_eq,scalarDivide,Nat.mul_comm (d i) (2^k)]
    split <;> simp_all

theorem divide_pack {b n k : Nat} {d f : Nat → Nat}
    (fits : ∀ i, i<n → ∀ j, j<k → d i*2^j<2^b) (bound : ∀ i, i<n → f i<2^b)
    (positive : ∀ i, i<n → 0<d i) (room : ∀ i, i<n → f i<d i*2^k) :
    divide b n (pack (b+1) n d) k (pack (b+1) n f) = pack (b+1) n (fun i => f i/d i) := by
  rw [divide_scalar k fits f bound]; exact encode_eq _ _ (fun i hi => scalar_quotient (positive i hi) k (f i) (room i hi))

/-- A fixed-point reciprocal underestimates an integer quotient by at most one
when its scale exceeds the numerator. The final comparison recovers the digit. -/
theorem reciprocal_correct {x d scale : Nat} (positive : 0<d) (room : x<scale) :
    let q:=x*(scale/d)/scale
    q+(if d*(q+1)≤x then 1 else 0)=x/d := by
  let a:=scale/d
  let q:=x*a/scale
  let y:=x/d
  have yp : y*d≤x := Nat.div_mul_le_self ..
  have ap : a*d≤scale := Nat.div_mul_le_self ..
  have qp : q*scale≤x*a := Nat.div_mul_le_self ..
  have qx : q*d≤x := by
    apply Nat.le_of_mul_le_mul_right (a:=q*d) (b:=x) (c:=scale) _ (by omega)
    calc
      q*d*scale = q*scale*d := by ac_rfl
      _ ≤ x*a*d := Nat.mul_le_mul_right d qp
      _ = x*(a*d) := by ac_rfl
      _ ≤ x*scale := Nat.mul_le_mul_left x ap
  have lo : q≤y := (Nat.le_div_iff_mul_le positive).mpr qx
  have rem : y*(scale%d) < scale := Nat.lt_of_le_of_lt (Nat.le_trans
    (Nat.mul_le_mul_left y (Nat.le_of_lt (Nat.mod_lt scale positive))) yp) room
  have span : y*scale < (q+2)*scale := by
    have bound : x*a<(q+1)*scale := (Nat.div_lt_iff_lt_mul (by omega : 0<scale)).mp (Nat.lt_succ_self q)
    have decomp : scale=a*d+scale%d := by simpa only [a,Nat.mul_comm d] using (Nat.div_add_mod scale d).symm
    calc
      y*scale = y*(a*d+scale%d) := congrArg (y*·) decomp
      _ = (y*d)*a+y*(scale%d) := by rw [Nat.mul_add]; congr 1; ac_rfl
      _ ≤ x*a+y*(scale%d) := Nat.add_le_add_right (Nat.mul_le_mul_right a yp) _
      _ < (q+1)*scale+scale := Nat.add_lt_add_of_lt_of_le bound (Nat.le_of_lt rem)
      _ = (q+2)*scale := (Nat.succ_mul (q+1) scale).symm
  have hi : y<q+2 := Nat.lt_of_mul_lt_mul_right span
  change q+(if d*(q+1)≤x then 1 else 0)=y
  have iff : d*(q+1) ≤ x ↔ q+1≤y := by rw [Nat.mul_comm d]; exact (Nat.le_div_iff_mul_le positive).symm
  split <;> omega

/-- Constant division across all packed rows uses one multiplication, one
shift, and one comparison. -/
def divideConstant (b n fraction kept d x : Nat) :=
  let q:=slice (b+1) n fraction kept ((2^fraction/d)*x)
  q+ge b n x (d*(q+units (b+1) n))

theorem divideConstant_pack {b n fraction kept d : Nat} {f : Nat → Nat}
    (positive : 0<d) (width : fraction+kept≤b+1)
    (input : ∀ i, i<n → f i<2^fraction) (small : ∀ i, i<n → f i<2^b)
    (product : ∀ i, i<n → (2^fraction/d)*f i<2^(b+1))
    (fits : ∀ i, i<n → (2^fraction/d)*f i / 2^fraction < 2^kept)
    (guard : ∀ i, i<n → d*((2^fraction/d)*f i / 2^fraction+1) < 2^b) :
    divideConstant b n fraction kept d (pack (b+1) n f) = pack (b+1) n (fun i => f i/d) := by
  let q:=fun i => (2^fraction/d)*f i / 2^fraction
  have cut : slice (b+1) n fraction kept ((2^fraction/d)*pack (b+1) n f) = pack (b+1) n q := by
    rw [←encode_mul,slice_pack (by omega) width product]
    exact encode_eq _ _ (fun i hi => by rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (fits i hi)])
  unfold divideConstant
  rw [cut]; dsimp only
  rw [units_eq (by omega),←encode_add,←encode_mul,ge_pack small guard,←encode_add]
  apply encode_eq; intro i hi
  have result:=reciprocal_correct positive (input i hi)
  simpa only [q,Nat.mul_comm (f i)] using result

end CoveringSystems.SavingLedger.PackedLanes.Arithmetic
