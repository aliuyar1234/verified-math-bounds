module

public import Track175.Interval.Matrices
public import Track175.Interval.RadialSlots
public import Track175.Interval.TrigSlots
public import Track175.Interval.MiddleDigit
public import Track175.ScalarBook

@[expose] public section

namespace Track175.Interval.Exact
open Record ScalarBook Words
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def distance (q : Term) : ℕ := match q.1 with
  | .scalar d => d
  | _ => 0

def soundScalar (q : Term) := decide (0 < distance q ∧ distance q ≤ 3000)
def scaledCoef (q : Term) := q.2 * 2000 * 2^33 / (distance q:ℤ)
def mass (q : Term) := |scaledCoef q|
def code (q : Term) := scaledCoef q * (B:ℤ)^(3000 - distance q)
def weightedSin (s : ℕ) (q : Term) := scaledCoef q * coord s (distance q)
def scalarSum (s : ℕ) := addUp (weightedSin s) scalarSheet

theorem scalar_link : addUp code scalarSheet = scalarCode := by decide +kernel
theorem scalar_mass : addUp mass scalarSheet ≤ 2^77 := by decide +kernel
theorem sound_all : scalarSheet.all soundScalar = true := by decide +kernel
theorem scalar_length : scalarSheet.length = 331 := by decide +kernel

theorem scalar_slots {s : ℕ} (hs : small 3001 88 s) (qs : List Term) (h : qs.all soundScalar) :
    Slot 3000 (addUp code qs * sg s 3001) (addUp (weightedSin s) qs)
      (addUp mass qs * 2^91) ∧ |addUp (weightedSin s) qs| ≤ addUp mass qs * 2^87 := by
  induction qs with
  | nil => simp only [addUp,zero_mul,abs_zero]; exact ⟨Slot.zero _,le_rfl⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨ha,hb⟩ := ih h.2
    have hu : 0 < distance q ∧ distance q ≤ 3000 := of_decide_eq_true h.1
    have hx := sg_slot (n := 3001) (y := s) (fun _ hj => small_le hs (by decide) hj)
      (show distance q < 3001 by omega)
    have hw := (shift_slots hx (3000-distance q)).mul (scaledCoef q)
    rw [Nat.sub_add_cancel hu.2,← mul_assoc] at hw
    simp only [addUp,add_mul]
    refine ⟨hw.add ha,(abs_add_le _ _).trans (add_le_add ?_ hb)⟩
    rw [weightedSin,abs_mul]
    exact mul_le_mul_of_nonneg_left (coord_bound hs hu.2) (abs_nonneg _)

theorem scalar_digit {s : ℕ} (hs : small 3001 88 s) :
    |mid (scalarCode * sg s 3001) 3000 - scalarSum s| ≤ 1 := by
  obtain ⟨ha,hb⟩ := scalar_slots hs _ sound_all
  rw [scalar_link] at ha
  have hm := scalar_mass
  apply mid_error ha
  · have hh : (2^77:ℤ)*2^91 < B := by decide
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm (by positivity)) hh
  · exact hb.trans ((mul_le_mul_of_nonneg_right hm (by positivity)).trans (by norm_num))

end Track175.Interval.Exact
