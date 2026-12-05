import AmbidextrousSofa.CoreSource
import AmbidextrousSofa.CoreInitial
import AmbidextrousSofa.EventState
import AmbidextrousSofa.CoverageMask

namespace AmbidextrousSofa.Radix
open IntegerChecks

structure CoreCatalog where
  read : Nat → CoreSource
  sound : ∀ i,(read i).check=true

def Conditions.covered (s : CoreSnapshot) (r : Conditions) := r.all (fun e =>
  let p := coreSnap s e.1
  decide (e.2.low≤p.1 ∧ p.2≤e.2.high))

theorem Conditions.of_covered {x : Nat → ℝ} {s : CoreSnapshot} {r : Conditions}
    (bounds : within (coreSnap s) (coreValues x)) (h : r.covered s=true) : r.hold x := by
  intro j b hb
  obtain ⟨hl,hu⟩ := of_decide_eq_true (List.all_eq_true.mp h _ hb)
  obtain ⟨l,u⟩ := bounds j
  have l' : (b.low:ℝ) ≤ (coreSnap s j).1 := by exact_mod_cast hl
  have u' : ((coreSnap s j).2:ℝ) ≤ b.high := by exact_mod_cast hu
  change (QBox.l b:ℝ)≤(formAt j).val x ∧ (formAt j).val x≤(QBox.u b:ℝ)
  simp only [QBox.l,QBox.u,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat]
  change ((coreSnap s j).1:ℝ)≤1000000*(formAt j).val x at l
  change 1000000*(formAt j).val x≤(coreSnap s j).2 at u
  constructor <;> linarith only [l,u,l',u']

structure CoreEvent where
  ids : List Nat
  mask : Nat

def CoreEvent.check (c : CoreCatalog) (s : CoreSnapshot) (e : CoreEvent) :=
  (e.ids.all fun i => (c.read i).rule.conditions.covered s) &&
    (maskOf (e.ids.map (fun i => (c.read i).row))==e.mask)

def CoreEvent.select (e : CoreEvent) (r : Record) := (r.bounds==coreDataBox) && covers e.mask r.count r.blob

theorem CoreEvent.realizes {ps z} (w : CoreWitness ps z) (c : CoreCatalog) (e : CoreEvent) (s : CoreSnapshot)
    (bounds : within (coreSnap s) (coreValues (coreColumn ps z))) (ok : e.check c s=true)
    (r : Record) (sel : e.select r=true) : r.bounds=coreDataBox ∧ selectedRows IntegerChecks.rows
      (Row.holds (fun i : Fin 177 => 1000000*coreColumn ps z i.val)) r.count r.blob := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp sel
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have he := beq_iff_eq.mp b
  refine ⟨beq_iff_eq.mp hl,coveredRows _ _ _ _ _ hr ?_⟩
  intro i hi
  rw [← he] at hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((mem_mask _).mp hi)
  exact (c.read j).realized w (c.sound j) (Conditions.of_covered bounds (List.all_eq_true.mp a _ hj))

def coreCut (k : Fin 9266) : CutInfo :=
  let r := (audited k).data
  ⟨r.form,r.sign,r.endpoint⟩

def goodCoreCut (e : CoreEvent) (k : Fin 9266) :=
  let r := (audited k).data
  e.select r && coreQuery r

def goodCoreEnd (e : CoreEvent) (k : Fin 9266) :=
  let r := (audited k).data
  e.select r && (r.objective.agrees ⟨0,0,0⟩ && decide (r.limit≤ -1))

def coreAdvance (s t : CoreSnapshot) (cuts : List CutInfo) :=
  (List.range 30).all (fun i => coreSnap t i==tightened (coreSnap s) cuts i)

theorem coreAdvance_sound {x : Nat → ℝ} {s t : CoreSnapshot} {cuts : List CutInfo}
    (bounds : within (coreSnap s) (coreValues x)) (actual : ∀ u ∈ cuts,u.valid (coreValues x))
    (ok : coreAdvance s t cuts=true) : within (coreSnap t) (coreValues x) := by
  intro i
  by_cases hi : i<30
  · have eq := beq_iff_eq.mp (List.all_eq_true.mp ok _ (List.mem_range.mpr hi))
    rw [eq]
    exact tightened_contains _ cuts bounds actual i
  · simp [coreSnap,hi,outside_core _ hi]

theorem coreNext {ps z} (w : CoreWitness ps z) (c : CoreCatalog) (e : CoreEvent) {s t : CoreSnapshot}
    (bounds : within (coreSnap s) (coreValues (coreColumn ps z))) (ok : e.check c s=true)
    (ks : List (Fin 9266)) (test : ks.all (goodCoreCut e)=true)
    (advance : coreAdvance s t (ks.map coreCut)=true) : within (coreSnap t) (coreValues (coreColumn ps z)) := by
  apply coreAdvance_sound bounds _ advance
  intro u hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
  obtain ⟨h,hh⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test _ hj)
  obtain ⟨hb,hr⟩ := e.realizes w c s bounds ok _ h
  exact core_contraction _ w.nonnegative w.bounded _ hb hr hh

theorem coreFinish {ps z} (w : CoreWitness ps z) (c : CoreCatalog) (e : CoreEvent) {s : CoreSnapshot}
    (bounds : within (coreSnap s) (coreValues (coreColumn ps z))) (ok : e.check c s=true)
    (k : Fin 9266) (test : goodCoreEnd e k=true) : False := by
  obtain ⟨h,hh⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hb,hr⟩ := e.realizes w c s bounds ok _ h
  exact core_terminal _ w.bounded _ hb hr ho (of_decide_eq_true hu)

theorem coreSplit {x : Nat → ℝ} {s a b : CoreSnapshot}
    (bounds : within (coreSnap s) (coreValues x)) (k : Nat) (cut : Int)
    (lt : coreAdvance s a [⟨k,1,cut⟩]=true) (rt : coreAdvance s b [⟨k,-1,cut⟩]=true) :
    within (coreSnap a) (coreValues x) ∨ within (coreSnap b) (coreValues x) := by
  rcases le_total (coreValues x k) (cut:ℝ) with h | h
  · left
    apply coreAdvance_sound bounds _ lt
    rintro u hu
    obtain rfl := List.mem_singleton.mp hu
    change (↑(1:ℤ):ℝ)*(coreValues x k-↑cut) ≤ 0
    simpa using sub_nonpos.mpr h
  · right
    apply coreAdvance_sound bounds _ rt
    rintro u hu
    obtain rfl := List.mem_singleton.mp hu
    change (↑(-1:ℤ):ℝ)*(coreValues x k-↑cut) ≤ 0
    push_cast
    linarith only [h]

end AmbidextrousSofa.Radix
