import AmbidextrousSofa.ApertureState

namespace AmbidextrousSofa.Radix

structure CutInfo where
  key : Nat
  sign : Int
  bound : Int

def CutInfo.valid (v : Nat → ℝ) (u : CutInfo) : Prop :=
  (u.sign:ℝ)*(v u.key-u.bound)≤0

abbrev Snapshot := List (Int × Int)

def snapshotAt (s : Snapshot) (i : Nat) := if i<96 then s.getD i (physicalInitial i) else physicalInitial i

def tightened (st : FormState) (cuts : List CutInfo) (i : Nat) : Int × Int :=
  cuts.foldl (fun p u => if i=u.key then
    (if u.sign= -1 then max p.1 u.bound else p.1,if u.sign=1 then min p.2 u.bound else p.2) else p) (st i)

theorem tightened_contains {v : Nat → ℝ} (st : FormState) (cuts : List CutInfo) (old : within st v)
    (good : ∀ u ∈ cuts,u.valid v) : within (tightened st cuts) v := by
  induction cuts generalizing st with
  | nil => exact old
  | cons u us ih =>
    let next := advanceOne st u.key u.sign u.bound
    have h := ih next (advanceOne_contains old _ _ _ (good u (by simp))) (fun q hq => good q (by simp [hq]))
    exact h

def snapshotsAgree (s t : Snapshot) (cuts : List CutInfo) : Bool :=
  (List.range 96).all (fun i => snapshotAt t i==tightened (snapshotAt s) cuts i)

theorem snapshotsAgree_sound {v : Nat → ℝ} {a b : Snapshot} {cuts : List CutInfo}
    (initial : within physicalInitial v) (old : within (snapshotAt a) v)
    (actual : ∀ c ∈ cuts,c.valid v) (ok : snapshotsAgree a b cuts=true) :
    within (snapshotAt b) v := by
  intro i
  by_cases hi : i<96
  · have eq := beq_iff_eq.mp (List.all_eq_true.mp ok _ (List.mem_range.mpr hi))
    rw [eq]
    exact tightened_contains _ cuts old actual i
  · simpa only [snapshotAt,ite_eq_right hi] using initial i

end AmbidextrousSofa.Radix
