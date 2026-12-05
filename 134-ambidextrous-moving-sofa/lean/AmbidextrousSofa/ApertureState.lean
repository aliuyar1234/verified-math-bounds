import AmbidextrousSofa.Apertures
import AmbidextrousSofa.ObjectiveRows
import Mathlib.Algebra.Order.Floor.Ring

namespace AmbidextrousSofa.Radix
open Set Slices Schedule

abbrev FormState := Nat → Int × Int
def within (s : FormState) (x : Nat → ℝ) := ∀ j, (s j).1 ≤ x j ∧ x j ≤ (s j).2

def physicalInitial (a : Nat) : Int × Int :=
  let c := co (firstAngle a)
  let t := si (firstAngle a)
  let l := t-c-c*t
  let u := t-c+c*t
  (⌊(c^2+min (l/5) ((61/100)*l))*100000⌋,⌈(c^2+max (u/5) ((61/100)*u))*100000⌉)

noncomputable def apertureValues (s : Set Plane) (z : ℝ) (a : Nat) : ℝ := 100000*aperture s z a

theorem initial_contains {s z} (b : Slices.SliceBody s z) (hz : z ∈ Icc (1/5:ℝ) (61/100)) :
    within physicalInitial (apertureValues s z) := by
  intro a
  let c := co (firstAngle a)
  let sn := si (firstAngle a)
  let lo := c^2+min ((sn-c-c*sn)/5) ((61/100)*(sn-c-c*sn))
  let hi := c^2+max ((sn-c+c*sn)/5) ((61/100)*(sn-c+c*sn))
  have hl := Int.floor_le (lo*100000)
  have hu := Int.le_ceil (hi*100000)
  have hl' : (⌊lo*100000⌋:ℝ) ≤ (lo:ℝ)*100000 := by exact_mod_cast hl
  have hu' : (hi:ℝ)*100000 ≤ (⌈hi*100000⌉:ℝ) := by exact_mod_cast hu
  have hh : (lo:ℝ) ≤ aperture s z a ∧ aperture s z a ≤ (hi:ℝ) := by
    simpa [lo,hi,c,sn] using aperture_initial b hz a
  change (⌊lo*100000⌋:ℝ)≤100000*aperture s z a ∧ 100000*aperture s z a≤(⌈hi*100000⌉:ℝ)
  constructor <;> linarith only [hl',hu',hh.1,hh.2]

def advanceOne (st : FormState) (key : Nat) (sign cut : Int) : FormState :=
  fun i => if i=key then
    (if sign= -1 then max (st i).1 cut else (st i).1, if sign=1 then min (st i).2 cut else (st i).2)
  else st i

theorem advanceOne_contains {st : FormState} {x : Nat → ℝ} (h : within st x) (key : Nat)
    (sign cut : Int) (claim : (sign:ℝ)*(x key-cut)≤0) : within (advanceOne st key sign cut) x := by
  intro i
  by_cases hi : i=key
  · subst i
    obtain ⟨hl,hu⟩ := h key
    simp only [advanceOne,ite_true]
    constructor
    · split_ifs with hs
      · subst sign
        rw [Int.cast_max,max_le_iff]
        exact ⟨hl,by norm_num at claim;linarith⟩
      · exact hl
    · split_ifs with hs
      · subst sign
        rw [Int.cast_min,le_min_iff]
        exact ⟨hu,by norm_num at claim;linarith⟩
      · exact hu
  · simpa only [advanceOne,ite_eq_right hi] using h i

def afterUpdates {bank} (st : FormState) (us : List (Update bank)) : FormState :=
  us.foldl (fun s u =>
    let r := u.proof.data
    advanceOne s (u.grid.key r.region r.form) r.sign r.endpoint) st

theorem afterUpdates_contains {bank} {st : FormState} {x : Nat → ℝ} (h : within st x) (us : List (Update bank))
    (ok : ∀ u ∈ us,u.residual x≤0) : within (afterUpdates st us) x := by
  induction us generalizing st with
  | nil => exact h
  | cons u us ih =>
    apply ih (advanceOne_contains h _ _ _ (ok u (by simp))) (fun w hw => ok w (List.mem_cons_of_mem _ hw))

theorem state_bracket {s z} (st : FormState) (hs : within st (apertureValues s z))
    (key : Nat) (l u : Int) (lo : l≤(st key).1) (hi : (st key).2≤u) :
    aperture s z key ∈ Icc (((l:ℚ)/100000:ℚ):ℝ) (((u:ℚ)/100000:ℚ):ℝ) := by
  obtain ⟨hl,hu⟩ := hs key
  have ha : (l:ℝ) ≤ (st key).1 := by exact_mod_cast lo
  have hb : ((st key).2:ℝ) ≤ u := by exact_mod_cast hi
  unfold apertureValues at hl hu
  push_cast
  constructor <;> linarith only [ha,hb,hl,hu]

end AmbidextrousSofa.Radix
