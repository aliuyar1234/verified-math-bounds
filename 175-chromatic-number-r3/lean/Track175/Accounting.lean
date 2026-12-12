module

public import Track175.Tail

@[expose] public section

/-! Each block is checked by reduction of integer arithmetic. The same
list defines the real-valued expression to which the bounds apply. -/
namespace Track175.Record
open Real

abbrev Term := Atom × ℤ

structure Totals where
  valid : Bool
  origin : ℤ
  even : ℤ
  odd : ℤ
  cost : ℕ
  deriving DecidableEq

def nil : Totals := ⟨true, 0, 0, 0, 0⟩

def join (a b : Totals) : Totals :=
  ⟨a.valid && b.valid, a.origin + b.origin, a.even + b.even, a.odd + b.odd, a.cost + b.cost⟩

def charge (a : Atom) (c : ℤ) : ℕ :=
  (c.natAbs * a.envelope.1) / a.envelope.2 + 1

def single (q : Term) : Totals :=
  ⟨q.1.valid, q.2 * q.1.atZero, q.2 * q.1.even, q.2 * q.1.odd, charge q.1 q.2⟩

def totals : List Term → Totals
  | [] => nil
  | q :: qs => join (single q) (totals qs)

noncomputable section

def eval : List Term → ℝ → ℝ
  | [], _ => 0
  | (a,c)::qs, t => c*a.eval t + eval qs t

structure Checked (f : ℝ → ℝ) (s : Totals) : Prop where
  origin : f 0 = (s.origin : ℝ)
  tail : ∀ t : ℝ, 17179 ≤ t → s.even * cos t^2 + s.odd * sin t^2 - s.cost ≤ f t

theorem empty_checked : Checked (fun _ => 0) nil := by
  constructor <;> simp [nil]

theorem join_checked {a b : Totals} {f g : ℝ → ℝ} (hf : Checked f a) (hg : Checked g b) :
    Checked (fun t => f t + g t) (join a b) := by
  constructor
  · simp [join, hf.origin, hg.origin]
  · intro t ht
    simp only [join, Int.cast_add, Nat.cast_add]
    linarith [hf.tail t ht, hg.tail t ht]

theorem charge_bound (a : Atom) (c : ℤ) (hp : 0 < a.envelope.2) :
    |(c : ℝ)| * ((a.envelope.1 : ℝ)/a.envelope.2) ≤ (charge a c : ℝ) := by
  rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hp : 0 < (a.envelope.2 : ℝ))]
  have hh : c.natAbs * a.envelope.1 ≤ charge a c * a.envelope.2 := by
    unfold charge
    rw [add_mul, one_mul, mul_comm (_ / _)]
    exact le_of_lt (by
      have := Nat.mod_lt (c.natAbs * a.envelope.1) hp
      have := Nat.mod_add_div (c.natAbs * a.envelope.1) a.envelope.2
      omega)
  simpa only [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs] using
    (Nat.cast_le (α := ℝ)).mpr hh

theorem single_checked (a : Atom) (c : ℤ) (ha : a.valid = true) :
    Checked (fun t => c * a.eval t) (single (a,c)) := by
  constructor
  · simp [single, a.origin]
  · intro t ht
    obtain ⟨hp,hb⟩ := a.tail ha ht
    have h := (mul_le_mul_of_nonneg_left hb (abs_nonneg (c : ℝ))).trans (charge_bound a c hp)
    rw [← abs_mul, abs_le, Atom.main] at h
    simp only [single, Int.cast_mul]
    linarith

theorem totals_checked (qs : List Term) (h : (totals qs).valid = true) :
    Checked (eval qs) (totals qs) := by
  induction qs with
  | nil => exact empty_checked
  | cons q qs ih =>
    rcases q with ⟨a,c⟩
    change (a.valid && (totals qs).valid) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨ha,hs⟩ := h
    exact join_checked (single_checked a c ha) (ih hs)

structure Block where
  f : ℝ → ℝ
  s : Totals
  verified : Checked f s

def block (qs : List Term) (z e o : ℤ) (b : ℕ)
    (h : totals qs = ⟨true,z,e,o,b⟩) : Block :=
  ⟨eval qs, ⟨true,z,e,o,b⟩, h ▸ totals_checked qs (by rw [h])⟩

def combine (a b : Block) : Block :=
  ⟨fun t => a.f t + b.f t, join a.s b.s, join_checked a.verified b.verified⟩

def combineAll : List Block → Block
  | [] => ⟨fun _ => 0, nil, empty_checked⟩
  | x :: xs => combine x (combineAll xs)

end
end Track175.Record
