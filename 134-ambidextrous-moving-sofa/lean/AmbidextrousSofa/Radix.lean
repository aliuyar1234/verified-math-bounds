import AmbidextrousSofa.RadixData
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AmbidextrousSofa.Radix

def repr : (n : ℕ) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + base*repr n (fun i => f i.succ)

theorem repr_sub (n : ℕ) (f g : Fin n → Int) :
    repr n (fun i => f i-g i) = repr n f-repr n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repr, repr, repr, ih]
    ring

theorem repr_add_mul (n : ℕ) (v : Int) (f g : Fin n → Int) :
    repr n (fun i => f i+v*g i) = repr n f+v*repr n g := by
  induction n with
  | zero => simp [repr]
  | succ n ih =>
    rw [repr, repr, repr, ih]
    ring

theorem low_repr {n : ℕ} (f : Fin (n+1) → Int) (h : |f 0| < half) :
    low (repr (n+1) f) = f 0 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  unfold low repr base half at *
  omega

theorem shift_repr {n : ℕ} (f : Fin (n+1) → Int) (h : |f 0| < half) :
    shift (repr (n+1) f) = repr n (fun i => f i.succ) := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  change (f 0 + base*repr n (fun i => f i.succ) + half)/base = _
  unfold base half at *
  omega

theorem upperBox_sound (bs : List (Int × Int)) (f : Fin bs.length → Int)
    (x : Fin bs.length → ℝ) (cap : ∀ i, |f i| < half)
    (hb : ∀ i, (bs.get i).1 ≤ x i ∧ x i ≤ (bs.get i).2) :
    (∑ i, (f i:ℝ)*x i) ≤ (upperBox bs (repr bs.length f) : ℝ) := by
  induction bs with
  | nil => simp [upperBox]
  | cons u bs ih =>
    rcases u with ⟨l,u⟩
    simp only [List.length_cons] at f x cap hb ⊢
    rw [Fin.sum_univ_succ]
    have h₀ := hb 0
    change (l:ℝ) ≤ x 0 ∧ x 0 ≤ (u:ℝ) at h₀
    simp only [upperBox, low_repr f (cap 0), shift_repr f (cap 0), Int.cast_add,
      Int.cast_mul]
    apply add_le_add _ (ih (fun i => f i.succ) (fun i => x i.succ)
      (fun i => cap i.succ) (fun i => hb i.succ))
    split
    · exact mul_le_mul_of_nonpos_left h₀.1 (by exact_mod_cast (le_of_lt ‹_ < _›))
    · exact mul_le_mul_of_nonneg_left h₀.2 (by exact_mod_cast (le_of_not_gt ‹¬ _ < _›))

def Row.holds {n : ℕ} (x : Fin n → ℝ) (r : Row) : Prop :=
  ∃ f : Fin n → Int, repr n f = r.code ∧ (∀ i, |f i| ≤ r.cap) ∧ (∑ i, (f i:ℝ)*x i) ≤ r.rhs

theorem Row.holds_addMul {n : ℕ} {x : Fin n → ℝ} {r s : Row} (hr : r.holds x)
    (w : Nat) (hs : s.holds x) : (r.addMul w s).holds x := by
  obtain ⟨f,hf,hcf,hr⟩ := hr
  obtain ⟨g,hg,hcg,hs⟩ := hs
  refine ⟨fun i => f i+w*g i, by rw [repr_add_mul,hf,hg]; rfl, ?_, ?_⟩
  · intro i
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg w)]
    exact add_le_add (hcf i) (mul_le_mul_of_nonneg_left (hcg i) (Int.natCast_nonneg w))
  · have he (i : Fin n) : ((f i+w*g i:Int):ℝ)*x i =
        (f i:ℝ)*x i + w*((g i:ℝ)*x i) := by push_cast; ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ ≤ ((r.rhs+w*s.rhs : Int) : ℝ)
    push_cast
    exact add_le_add hr (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg w))

theorem upper_sound (bs : List (Int × Int)) {x : Fin bs.length → ℝ}
    (hb : ∀ i, (bs.get i).1 ≤ x i ∧ x i ≤ (bs.get i).2)
    {r : Row} (hr : r.holds x) (o : Row) (f : Fin bs.length → Int)
    (hf : repr bs.length f = o.code) (hc : ∀ i, |f i| ≤ o.cap)
    (safe : o.cap+r.cap < half) :
    (o.rhs : ℝ) + (∑ i, (f i:ℝ)*x i) ≤ (upper bs o r : ℝ) := by
  obtain ⟨g,hg,hcg,hr⟩ := hr
  have cap (i) : |f i-g i| < half := (abs_sub _ _).trans_lt
    (lt_of_le_of_lt (add_le_add (hc i) (hcg i)) safe)
  have hu := upperBox_sound bs (fun i => f i-g i) x cap hb
  rw [repr_sub,hf,hg] at hu
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib] at hu
  unfold upper
  push_cast
  linarith only [hu,hr]

theorem repr_sum (n : ℕ) (f : Fin n → Int) : repr n f = ∑ i, f i*base^i.val := by
  induction n with
  | zero => simp [repr]
  | succ n ih =>
    rw [repr, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem bitPosition (i : ℕ) : (Int.ofNat (1 <<< (96*i))) = base^i := by
  rw [Nat.one_shiftLeft,pow_mul,Int.ofNat_eq_natCast, Nat.cast_pow]
  rfl

noncomputable def termValue {n : ℕ} (x : Fin n → ℝ) : List (Nat × Int) → ℝ
  | [] => 0
  | (k,a)::ts => (if h : k < n then (a:ℝ)*x ⟨k,h⟩ else 0)+termValue x ts

theorem sparseRow_represents {n : ℕ} (ts : List (Nat × Int)) (rhs : Int) (x : Fin n → ℝ)
    (indices : ∀ t ∈ ts, t.1 < n) :
    ∃ f : Fin n → Int, repr n f = (sparseRow rhs ts).code ∧ (∀ i, |f i| ≤ (sparseRow rhs ts).cap)
      ∧ (∑ i, (f i:ℝ)*x i) = termValue x ts := by
  induction ts with
  | nil =>
    refine ⟨fun _ => 0, by simp [repr_sum,sparseRow], by simp [sparseRow], by simp [termValue]⟩
  | cons t ts ih =>
    rcases t with ⟨k,a⟩
    have hk : k < n := indices (k,a) (by simp)
    let j : Fin n := ⟨k,hk⟩
    obtain ⟨f, hcode,hcap,hval⟩ := ih (fun t ht => indices t (List.mem_cons_of_mem _ ht))
    let g : Fin n → Int := fun i => if i=j then a else 0
    have hg : repr n g = a*base^k := by
      rw [repr_sum]
      simp [g,ite_mul,j]
    refine ⟨fun i => f i+1*g i, ?_, ?_, ?_⟩
    · rw [repr_add_mul, hg, hcode,one_mul]
      change _ = a*(Int.ofNat (1 <<< (96*k)))+(sparseRow rhs ts).code
      rw [bitPosition, add_comm]
    · intro i
      simp only [one_mul]
      apply (abs_add_le ..).trans
      have hh : |g i| ≤ |a| := by by_cases h : i=j <;> simp [g,h]
      simpa [sparseRow,Int.natCast_natAbs,add_comm] using add_le_add (hcap i) hh
    · simp only [one_mul,Int.cast_add,add_mul,Finset.sum_add_distrib,hval]
      simp [termValue,hk,g,j,ite_mul,apply_ite,add_comm]

theorem sparseRow_rhs (ts : List (Nat × Int)) (rhs : Int) : (sparseRow rhs ts).rhs = rhs := by
  cases ts <;> rfl

theorem valid_sparseRow {n : ℕ} (ts : List (Nat × Int)) (rhs : Int) (x : Fin n → ℝ)
    (indices : ∀ t ∈ ts, t.1 < n) (hr : termValue x ts ≤ rhs) : (sparseRow rhs ts).holds x := by
  obtain ⟨f, hcode, hc, hv⟩ := sparseRow_represents ts rhs x indices
  exact ⟨f,hcode,hc,by rwa [sparseRow_rhs,hv]⟩

def selectedRows (bank : Bank) (P : Row → Prop) : Nat → Nat → Prop
  | 0, _ => True
  | n+1, blob => P (bank.get (blob % 65536)) ∧ selectedRows bank P n (blob >>> 56)

theorem aggregate_holds {n : ℕ} {x : Fin n → ℝ} (bank : Bank)
    (count blob : Nat) (valid : selectedRows bank (Row.holds x) count blob)
    (r : Row) (hr : r.holds x) : (aggregate bank count blob r).holds x := by
  induction count generalizing blob r with
  | zero => exact hr
  | succ k ih => exact ih _ valid.2 _ (Row.holds_addMul hr _ valid.1)

theorem zero_holds {n : ℕ} (x : Fin n → ℝ) : (Row.mk 0 0 0).holds x := by
  refine ⟨fun _ => 0, ?_, by simp, by simp⟩
  suffices hh : ∀ k, repr k (fun _ => 0) = 0 from hh n
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [repr, ih, mul_zero, add_zero]

theorem check_sound (bank : Bank) (bs : List (Int × Int)) {x : Fin bs.length → ℝ}
    (hb : ∀ i, (bs.get i).1 ≤ x i ∧ x i ≤ (bs.get i).2)
    (count blob : Nat) (o : Row) (expected limit : Int)
    (valid : selectedRows bank (Row.holds x) count blob)
    (f : Fin bs.length → Int) (hf : repr bs.length f = o.code) (hc : ∀ i, |f i| ≤ o.cap)
    (verified : check bank bs count blob o expected limit = true) :
    (o.rhs : ℝ) + (∑ i, (f i:ℝ)*x i) ≤ (limit:ℝ) := by
  let r := aggregate bank count blob ⟨0,0,0⟩
  have hh : (o.cap+r.cap < half ∧ upper bs o r = expected) ∧ expected ≤ limit := by
    simpa [check, r] using verified
  have hu := upper_sound bs hb (aggregate_holds bank count blob valid _ (zero_holds x)) o f hf hc hh.1.1
  apply hu.trans
  exact_mod_cast hh.1.2.le.trans hh.2

end AmbidextrousSofa.Radix
