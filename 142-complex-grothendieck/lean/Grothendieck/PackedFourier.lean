import Grothendieck.AngularCoefficients

namespace Grothendieck.Harmonic

/-- Polynomial evaluation in integers, with coefficients in ascending order. -/
def pack (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::cs => c+B*pack B cs

private theorem pack_add (B : ℤ) (p q : List ℤ) : pack B (add p q)=pack B p+pack B q := by
  induction p generalizing q with
  | nil => simp [pack,add]
  | cons a p ih => cases q <;> simp [pack,add,ih]; ring

private theorem pack_map (B t : ℤ) (p : List ℤ) : pack B (p.map (t*·))=t*pack B p := by
  induction p with
  | nil => simp [pack]
  | cons a p ih => simp [pack,ih]; ring

private theorem pack_product (B : ℤ) (p q : List ℤ) : pack B (product p q)=pack B p*pack B q := by
  induction p with
  | nil => simp [pack,product]
  | cons a p ih => simp [pack,product,pack_add,pack_map,ih]; ring

private theorem pack_pad (B : ℤ) (p : List ℤ) (k : ℕ) :
    pack B (List.replicate k 0++p)=B^k*pack B p := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,pack,ih,pow_succ]; ring

def packedNumerator (B : ℤ) (p : List ℤ) : ℤ :=
  B^32*(3*(scale:ℤ)^2)*pack B p-(pack B p)^2*pack B p.reverse

theorem packedNumerator_eq (B : ℤ) (p : List ℤ) : packedNumerator B p=pack B (angularNumerator p) := by
  simp only [packedNumerator,angularNumerator,pack_add,pack_pad,pack_map,pack_product]; ring

private theorem l1_add (p q : List ℤ) : l1 (add p q)≤l1 p+l1 q := by
  induction p generalizing q with
  | nil => simp [add,l1]
  | cons a p ih =>
    cases q with
    | nil => simp [add,l1]
    | cons b q =>
      simp only [add,l1]
      have := Int.natAbs_add_le a b
      have := ih q
      omega

private theorem l1_map (t : ℤ) (p : List ℤ) : l1 (p.map (t*·))=t.natAbs*l1 p := by
  induction p with
  | nil => simp [l1]
  | cons a p ih => simp [l1,ih,Nat.mul_add,Int.natAbs_mul]

private theorem l1_product (p q : List ℤ) : l1 (product p q)≤l1 p*l1 q := by
  induction p with
  | nil => simp [product,l1]
  | cons a p ih =>
    apply (l1_add ..).trans
    simp only [l1_map,l1,Int.natAbs_zero,zero_add,Nat.add_mul]
    omega

private theorem l1_append (p q : List ℤ) : l1 (p++q)=l1 p+l1 q := by
  induction p with
  | nil => simp [l1]
  | cons a p ih => simp [l1,ih,Nat.add_assoc]

private theorem l1_reverse (p : List ℤ) : l1 p.reverse=l1 p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [l1_append,ih,l1,Nat.add_comm]

def digitBound (p : List ℤ) : ℕ := 3*scale^2*l1 p+(l1 p)^3+1

private theorem l1_angular (p : List ℤ) : l1 (angularNumerator p)<digitBound p := by
  apply lt_of_le_of_lt (l1_add ..)
  rw [l1_append,l1_map,l1_map]
  have h := l1_product p (product p p.reverse)
  have hh := l1_product p p.reverse
  rw [l1_reverse] at hh
  have hh' := h.trans (Nat.mul_le_mul_left _ hh)
  have hz : l1 (List.replicate 32 0)=0 := by decide +kernel
  simp only [hz,zero_add,Int.natAbs_neg,Int.natAbs_one,one_mul,digitBound]
  change 3*scale^2*l1 p+_ < _
  exact Nat.lt_succ_of_le (Nat.add_le_add_left (by simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using hh') _)

private theorem abs_mem {p : List ℤ} {c : ℤ} (hc : c∈p) : c.natAbs≤l1 p := by
  induction p with
  | nil => simp at hc
  | cons a p ih =>
    rcases List.mem_cons.mp hc with rfl|hc
    · simp [l1]
    · simp only [l1]; exact (ih hc).trans (Nat.le_add_left _ _)

/-- The offset in each digit lets Euclidean division recover a signed coefficient. -/
def offset (B D : ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => D+B*offset B D k

def getDigit (B D x : ℤ) (j : ℕ) : ℤ := x/B^j % B-D

theorem unpack (B D : ℤ) (hB : 0<B) (p : List ℤ)
    (hp : ∀ c∈p, 0≤c+D ∧ c+D<B) (j : ℕ) (hj : j<p.length) :
    getDigit B D (pack B p+offset B D p.length) j=p[j] := by
  induction p generalizing j with
  | nil => simp at hj
  | cons a p ih =>
    have ha := hp a (List.mem_cons_self ..)
    have hrest := ih (fun c hc => hp c (List.mem_cons_of_mem _ hc))
    have he : pack B (a::p)+offset B D (a::p).length =
        (a+D)+B*(pack B p+offset B D p.length) := by simp [offset,pack]; ring
    rw [he]
    cases j with
    | zero =>
      simp [getDigit,Int.add_mul_emod_self_left,Int.emod_eq_of_lt ha.1 ha.2]
    | succ j =>
      have hj' : j<p.length := by simpa using hj
      rw [List.getElem_cons_succ,← hrest j hj']
      unfold getDigit
      rw [pow_succ',← Int.ediv_ediv_of_nonneg hB.le, Int.add_mul_ediv_left _ _ hB.ne',
        Int.ediv_eq_zero_of_lt ha.1 ha.2,zero_add]

def packedCoefficient (p : List ℤ) (j : ℕ) : ℤ :=
  let D : ℤ := digitBound p
  let B := 2*D
  getDigit B D (packedNumerator B p+offset B D 97) j

theorem packedCoefficient_correct (p : List ℤ) (hp : p.length=33) (j : Fin 97) :
    packedCoefficient p j.val = (angularNumerator p)[j.val]?.getD 0 := by
  let D : ℤ := digitBound p
  have hd : 0<D := by dsimp [D,digitBound]; positivity
  have hl := angularNumerator_length hp
  have hj : j.val<(angularNumerator p).length := by simpa only [hl] using j.isLt
  have hb (c : ℤ) (hc : c∈angularNumerator p) : 0≤c+D ∧ c+D<2*D := by
    have hh := (abs_mem hc).trans_lt (l1_angular p)
    change c.natAbs < digitBound p at hh
    dsimp [D]
    omega
  change getDigit (2*D) D (packedNumerator (2*D) p+offset (2*D) D 97) _ = _
  rw [packedNumerator_eq,List.getElem?_eq_getElem hj]
  simpa only [hl,Option.getD_some] using unpack _ D (by omega) _ hb _ hj

/-- A common radix may be used for a whole table of independently verified input polynomials. -/
theorem fixedPackedCoefficient_correct (D : ℤ) (p : List ℤ) (hp : p.length=33)
    (hD : (digitBound p : ℤ)≤D) (j : Fin 97) :
    getDigit (2*D) D (packedNumerator (2*D) p+offset (2*D) D 97) j.val =
      (angularNumerator p)[j.val]?.getD 0 := by
  have hd : 0<(digitBound p:ℤ) := by unfold digitBound; positivity
  have hl := angularNumerator_length hp
  have hj : j.val<(angularNumerator p).length := by simpa only [hl] using j.isLt
  have hb (c : ℤ) (hc : c∈angularNumerator p) : 0≤c+D ∧ c+D<2*D := by
    have hh := (abs_mem hc).trans_lt (l1_angular p)
    omega
  rw [packedNumerator_eq,List.getElem?_eq_getElem hj]
  simpa only [hl,Option.getD_some] using unpack _ D (by omega) _ hb _ hj

end Grothendieck.Harmonic
