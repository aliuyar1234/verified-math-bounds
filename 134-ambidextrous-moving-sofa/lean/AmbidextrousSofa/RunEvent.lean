import AmbidextrousSofa.IndividualQuery
import AmbidextrousSofa.RowLookup
import AmbidextrousSofa.EventState

namespace AmbidextrousSofa.Radix
open IntegerChecks MeasureTheory Set Slices

/-- All positively weighted row numbers in an event belong to the supplied
physical sources for this grid and these previously established brackets. -/
structure EventRows where
  grid : Grid
  refs : List RowRef
  mask : Nat

def EventRows.check (m e : Fin 8) (s : Snapshot) (t : EventRows) :=
  t.refs.all (RowRef.applies m e t.grid (snapshotAt s)) && (sourceMask t.refs==t.mask)

def EventRows.select (t : EventRows) (m e : Fin 8) (r : Record) :=
  (r.bounds==fixedBox m e t.grid) && covers t.mask r.count r.blob

private theorem EventRows.rows {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) {state : Snapshot} (t : EventRows)
    (actual : within (snapshotAt state) (apertureValues s z)) (ok : t.check m e state=true) (r : Record)
    (selected : t.select m e r=true) :
    r.bounds=fixedBox m e t.grid ∧ selectedRows IntegerChecks.rows
      (Row.holds (fun i : Fin (columnCount b t.grid) => 100000*column b t.grid i.val)) r.count r.blob := by
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp selected
  obtain ⟨hr,he⟩ := Bool.and_eq_true_iff.mp ok
  have eq := beq_iff_eq.mp he
  refine ⟨beq_iff_eq.mp hb,coveredRows _ _ _ _ _ hc ?_⟩
  rw [← eq]
  exact sourceMask_sound b compact large _ _ actual _ hr

def cutFrom (m e : Fin 8) (g : Grid) (k : Fin 9266) : CutInfo :=
  let r := (audited k).data
  ⟨rosterAngle m e g r.form,r.sign,r.endpoint⟩

def goodCut (m e : Fin 8) (t : EventRows) (k : Fin 9266) : Bool :=
  let r := (audited k).data
  t.select m e r && signedCheck m e t.grid r

theorem eventCut {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) {state : Snapshot} (t : EventRows)
    (actual : within (snapshotAt state) (apertureValues s z)) (ok : t.check m e state=true)
    (k : Fin 9266) (test : goodCut m e t k=true) :
    (cutFrom m e t.grid k).valid (apertureValues s z) := by
  obtain ⟨h,hh⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨hx,hr⟩ := t.rows b compact large actual ok _ h
  exact signed_from_rows b _ _ hx hr hh

theorem eventNext {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) {old next : Snapshot} (t : EventRows)
    (actual : within (snapshotAt old) (apertureValues s z)) (ok : t.check m e old=true)
    (ks : List (Fin 9266)) (test : ks.all (goodCut m e t)=true)
    (advance : snapshotsAgree old next (ks.map (cutFrom m e t.grid))=true) :
    within (snapshotAt next) (apertureValues s z) := by
  apply snapshotsAgree_sound (initial_contains (finitePoseBody b.toFinitePoses) b.scale) actual _ advance
  intro u hu
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
  exact eventCut b compact large t actual ok _ (List.all_eq_true.mp test _ hk)

def goodEnd (m e : Fin 8) (t : EventRows) (k : Fin 9266) :=
  let r := (audited k).data
  t.select m e r && endCheck r

theorem eventEnd {S s m e z} (b : CaseBody S s m e z) (compact : IsCompact S)
    (large : ENNReal.ofReal screeningThreshold ≤ volume S) {old : Snapshot} (t : EventRows)
    (actual : within (snapshotAt old) (apertureValues s z)) (ok : t.check m e old=true)
    (k : Fin 9266) (test : goodEnd m e t k=true) : False := by
  obtain ⟨h,hh⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨hx,hr⟩ := t.rows b compact large actual ok _ h
  exact end_from_rows b _ _ hx hr hh

theorem empty_snapshot {s z} (b : SliceBody s z) (hz : z ∈ Icc (1/5:ℝ) (61/100)) :
    within (snapshotAt []) (apertureValues s z) := by
  have h := initial_contains b hz
  intro i
  simpa [snapshotAt] using h i

end AmbidextrousSofa.Radix
