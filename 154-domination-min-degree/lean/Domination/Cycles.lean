import Domination.LowDegree
import Domination.Paths
import Domination.Layers

namespace Domination

theorem two_only [DecidableEq α] (l : List α) (hl : l.length ≤ 2) {a b x : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hx : x ∈ l) : x=a ∨ x=b := by
  by_cases he : x=a
  · exact Or.inl he
  by_cases hf : x=b
  · exact Or.inr hf
  have hn : [a,b,x].Nodup := by simp [hab,Ne.symm he,Ne.symm hf]
  have hs : [a,b,x] ⊆ l := by simpa using And.intro ha (And.intro hb hx)
  have := hn.length_le_of_subset hs
  simp at this
  omega

theorem one_only (l : List α) (hl : l.length ≤ 1) {a x : α} (ha : a ∈ l) (hx : x ∈ l) : x=a := by
  cases l with
  | nil => simp at ha
  | cons u us =>
    have he : us=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    simp_all

structure Cycle (n : Nat) where
  len : Nat
  large : 3 ≤ len
  vertex : Fin len → Fin n
  inj : ∀ i j, vertex i = vertex j → i=j

def Cycle.nodes (C : Cycle n) := (List.finRange C.len).map C.vertex

theorem Cycle.nodup (C : Cycle n) : C.nodes.Nodup :=
  (List.nodup_finRange _).map C.vertex (fun a b hn he => hn (C.inj a b he))

@[simp] theorem Cycle.length_nodes (C : Cycle n) : C.nodes.length=C.len := by simp [Cycle.nodes]
@[simp] theorem Cycle.index_mem (C : Cycle n) (i : Fin C.len) : C.vertex i ∈ C.nodes :=
  List.mem_map.mpr ⟨i,by simp,rfl⟩

def Cycle.next (C : Cycle n) (i : Fin C.len) : Fin C.len :=
  ⟨if i.val+1<C.len then i.val+1 else 0, by have := C.large; split <;> omega⟩

def Cycle.prev (C : Cycle n) (i : Fin C.len) : Fin C.len :=
  ⟨if i.val=0 then C.len-1 else i.val-1, by have := C.large; split <;> omega⟩

theorem Cycle.next_prev (C : Cycle n) (i : Fin C.len) : C.next (C.prev i) = i := by
  apply Fin.ext
  have := C.large
  simp only [Cycle.next,Cycle.prev]
  split <;> split <;> omega

theorem Cycle.neighbors_distinct (C : Cycle n) (i : Fin C.len) : C.vertex (C.prev i) ≠ C.vertex (C.next i) := by
  intro he
  have eq := congrArg Fin.val (C.inj _ _ he)
  have := C.large
  simp only [Cycle.next,Cycle.prev] at eq
  split at eq <;> split at eq <;> omega

def Cycle.Follows (C : Cycle n) (G : SimpleGraph n) : Prop :=
  ∀ i, G.adj (C.vertex i) (C.vertex (C.next i)) = true

theorem Cycle.closed_of_degree (C : Cycle n) (G : SimpleGraph n) (D : List (Fin n)) (edges : C.Follows G)
    (sub : C.nodes ⊆ white G D) (hw : ∀ x ∈ C.nodes, whiteDegree G (white G D) x ≤ 2) :
    ClosedWhite G D C.nodes := by
  refine ⟨sub,?_⟩
  intro x hx y hy hxy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  have before := edges (C.prev i)
  rw [C.next_prev] at before
  have hp := List.mem_filter.mpr ⟨sub (C.index_mem (C.prev i)),(G.symm _ _).trans before⟩
  have hn := List.mem_filter.mpr ⟨sub (C.index_mem (C.next i)),edges i⟩
  have he := two_only _ (hw _ (C.index_mem i)) hp hn (C.neighbors_distinct i)
    (List.mem_filter.mpr ⟨hy,hxy⟩)
  obtain he | he := he <;> rw [he] <;> exact C.index_mem _

def Cycle.cover (C : Cycle n) := (pathCenters C.len (by have := C.large; omega)).map C.vertex

theorem Cycle.cover_spec (C : Cycle n) (G : SimpleGraph n) (edges : C.Follows G) :
    C.cover.length=(C.len+2)/3 ∧ C.cover ⊆ C.nodes ∧ ∀ v ∈ C.nodes, covers G C.cover v = true := by
  have hs := pathCenters_cover G C.len (by have := C.large; omega) C.vertex (by
    intro i j he
    have hh : C.next i = j := by
      apply Fin.ext
      simp only [Cycle.next]
      split <;> omega
    exact hh ▸ edges i)
  refine ⟨hs.1,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact C.index_mem i
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hs.2 i

private def UniquePrefix (f : Nat → α) (t : Nat) :=
  ∀ i, i<t → ∀ j, j<t → f i=f j → i=j

private theorem first_repeat (f : Nat → α) (s : List α) (inside : ∀ i, f i ∈ s) :
    ∃ i j, i<j ∧ f i=f j ∧ UniquePrefix f j := by
  have fails : ¬ UniquePrefix f (s.length+1) := by
    intro hu
    have hn : ((List.range (s.length+1)).map f).Nodup :=
      List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun hi hj hn he => hn
        (hu _ (List.mem_range.mp hi) _ (List.mem_range.mp hj) he)) List.nodup_range)
    have sub : (List.range (s.length+1)).map f ⊆ s := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact inside i
    have hl := hn.length_le_of_subset sub
    simp at hl
    omega
  generalize s.length+1=t at fails
  induction t with
  | zero => exact False.elim (fails (by intro i hi; omega))
  | succ t ih =>
    by_cases h : UniquePrefix f t
    · apply Classical.byContradiction
      intro neg
      apply fails
      intro i hi j hj eq
      by_cases it : i=t
      · subst i
        by_cases jt : j=t
        · exact jt.symm
        · exact False.elim (neg ⟨j,t,by omega,eq.symm,h⟩)
      · by_cases jt : j=t
        · subst j
          exact False.elim (neg ⟨i,t,by omega,eq,h⟩)
        · exact h i (by omega) j (by omega) eq
    · exact ih h

/-- In a finite nonempty region containing both white neighbors of each of
    its degree-two vertices, following the other edge eventually closes a cycle. -/
theorem find_cycle (G : SimpleGraph n) (R W : List (Fin n)) (hne : R ≠ [])
    (wn : W.Nodup) (closed : ∀ x ∈ R, ∀ y ∈ W, G.adj x y = true → y ∈ R)
    (reg : ∀ x ∈ R, whiteDegree G W x = 2) :
    ∃ C : Cycle n, C.nodes ⊆ R ∧ C.Follows G := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil R hne
  have neighbors (v) (hv : v ∈ R) : ∃ y z, y ∈ R ∧ z ∈ R ∧ G.adj v y = true ∧ G.adj v z = true ∧ y≠z := by
    let N := W.filter (G.adj v)
    have hl : N.length=2 := reg v hv
    have hd : N.Nodup := List.filter_sublist.nodup wn
    have mem (y) (hy : y ∈ N) : y ∈ R ∧ G.adj v y = true :=
      ⟨closed v hv y (List.mem_filter.mp hy).1 (List.mem_filter.mp hy).2,(List.mem_filter.mp hy).2⟩
    generalize N=l at hl hd mem
    cases l with
    | nil => simp at hl
    | cons a l => cases l with
      | nil => simp at hl
      | cons b tail =>
        have ha := mem a (by simp)
        have hb := mem b (by simp)
        exact ⟨a,b,ha.1,hb.1,ha.2,hb.2,fun e => (List.nodup_cons.mp hd).1 (by simp [e])⟩
  let State := {p : Fin n × Fin n // p.1 ∈ R ∧ p.2 ∈ R ∧ G.adj p.1 p.2 = true}
  obtain ⟨y,_,hy,_,hxy,_⟩ := neighbors x hx
  let init : State := ⟨(x,y),hx,hy,hxy⟩
  have step (s : State) : ∃ z, z ∈ R ∧ G.adj s.val.2 z = true ∧ z ≠ s.val.1 := by
    obtain ⟨a,b,ha,hb,hva,hvb,hne⟩ := neighbors s.val.2 s.property.2.1
    by_cases he : a=s.val.1
    · exact ⟨b,hb,hvb,he ▸ Ne.symm hne⟩
    · exact ⟨a,ha,hva,he⟩
  let advance (s : State) : State := ⟨(s.val.2,(step s).choose),s.property.2.1,
    (step s).choose_spec.1,(step s).choose_spec.2.1⟩
  let walk (i : Nat) : State := Nat.rec init (fun _ s => advance s) i
  let f (i : Nat) := (walk i).val.1
  have inside (i) : f i ∈ R := (walk i).property.1
  have adj (i) : G.adj (f i) (f (i+1)) = true := (walk i).property.2.2
  have nb (i) : f (i+2) ≠ f i := (step (walk i)).choose_spec.2.2
  obtain ⟨i,j,hij,eq,unique⟩ := first_repeat f R inside
  have size : 3 ≤ j-i := by
    by_cases h1 : j=i+1
    · rw [h1] at eq
      have hh := adj i
      rw [← eq,G.loopless] at hh
      contradiction
    by_cases h2 : j=i+2
    · rw [h2] at eq
      exact False.elim (nb i eq.symm)
    omega
  let C : Cycle n := ⟨j-i,size,fun p => f (i+p.val),by
    intro p q eq
    have e := unique (i+p.val) (by omega) (i+q.val) (by omega) eq
    apply Fin.ext
    omega⟩
  refine ⟨C,?_,?_⟩
  · intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact inside _
  · intro p
    have pp : p.val < j-i := p.isLt
    change G.adj (f (i+p.val)) (f (i+(if p.val+1<j-i then p.val+1 else 0))) = true
    split
    · simpa only [Nat.add_assoc] using adj (i+p.val)
    · have he : i+p.val+1=j := by omega
      have hh := adj (i+p.val)
      rw [he,← eq] at hh
      simpa using hh

end Domination
