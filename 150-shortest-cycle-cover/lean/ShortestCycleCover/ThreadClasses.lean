import ShortestCycleCover.CircuitContraction
import ShortestCycleCover.GeneralLog

namespace ShortestCycleCover.Graph

/-- Two incident edges at a degree-two vertex carry the same flow label.
    The equivalence relation is generated on edge IDs, including loops. -/
inductive ThreadLink (G : Graph) : G.Edge → G.Edge → Prop where
  | refl (a : G.Edge) : ThreadLink G a a
  | step {a b : G.Edge} (v : G.Vertex) (two : G.wholeDegree v=2)
      (left : G.incident v a=true) (right : G.incident v b=true) : ThreadLink G a b
  | symm {a b} : ThreadLink G a b → ThreadLink G b a
  | trans {a b c} : ThreadLink G a b → ThreadLink G b c → ThreadLink G a c

def threadSetoid (G : Graph) : Setoid G.Edge := ⟨G.ThreadLink,⟨.refl,.symm,.trans⟩⟩

noncomputable def threadRoot (G : Graph) (e : G.Edge) : G.Edge :=
  Classical.choose (Quotient.exists_rep (Quotient.mk G.threadSetoid e))

theorem threadRoot_link (G : Graph) (e : G.Edge) : G.ThreadLink (G.threadRoot e) e :=
  Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk G.threadSetoid e)))

theorem threadRoot_eq {G : Graph} {a b : G.Edge} (h : G.ThreadLink a b) : G.threadRoot a=G.threadRoot b :=
  congrArg (fun q : Quotient G.threadSetoid => Classical.choose (Quotient.exists_rep q)) (Quotient.sound (s:=G.threadSetoid) h)

theorem threadRoot_id (G : Graph) (e : G.Edge) : G.threadRoot (G.threadRoot e)=G.threadRoot e :=
  threadRoot_eq (G.threadRoot_link e)

theorem thread_value {G : Graph} (f : G.Mask) (ef : G.Even f) {a b : G.Edge} (h : G.ThreadLink a b) : f a=f b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | @step a b v two ha hb =>
    have l := degree_two_omission f ef v two a ha
    have r := degree_two_omission f ef v two b hb
    cases ea : f a <;> cases eb : f b <;> simp_all

noncomputable def threadRoots (G : Graph) (C : G.Mask) :=
  G.edges.filter (fun e => C e && decide (G.threadRoot e=e))

noncomputable def threadCell (G : Graph) (C : G.Mask) (a : G.Edge) : G.Mask :=
  fun i => C i && decide (a=G.threadRoot i)

theorem root_present {G : Graph} {C : G.Mask} (even : G.Even C) {e : G.Edge} (he : C e=true) :
    G.threadRoot e ∈ G.threadRoots C := by
  have eq := thread_value C even (G.threadRoot_link e)
  simp [threadRoots,G.threadRoot_id,eq,he]

theorem root_properties {G : Graph} {C : G.Mask} {a : G.Edge} (h : a ∈ G.threadRoots C) :
    G.threadRoot a=a ∧ C a=true := by
  have p := List.mem_filter.mp h
  have both := (Bool.and_eq_true _ _).mp p.2
  exact ⟨of_decide_eq_true both.2,both.1⟩

theorem threadCell_positive {G : Graph} {C : G.Mask} {a : G.Edge} (h : a ∈ G.threadRoots C) :
    0<G.size (G.threadCell C a) := by
  obtain ⟨fix,on⟩ := root_properties h
  exact (G.size_positive_iff _).mpr ⟨a,by simp [threadCell,on,fix]⟩

theorem threadCell_low_degree {G : Graph} {C : G.Mask} (even : G.Even C) (a : G.Edge) (v : G.Vertex)
    (two : G.wholeDegree v=2) : G.degree (G.threadCell C a) v%2=0 := by
  obtain ⟨e,_,he⟩ := incident_exists (G:=G) (fun _ => true) v (by change 0<G.wholeDegree v; omega)
  have constant (i : G.Edge) (hi : G.incident v i=true) : G.threadCell C a i=G.threadCell C a e := by
    have link := ThreadLink.step v two hi he
    simp [threadCell,thread_value C even link,threadRoot_eq link]
  have eq : G.degree (G.threadCell C a) v =
      (G.threadCell C a e).toNat * G.wholeDegree v := by
    unfold wholeDegree degree
    change nsum G.edges _=(G.threadCell C a e).toNat*nsum G.edges _
    rw [← nsum_scale]; apply nsum_congr; intro i _
    cases hit : G.incident v i with
    | false => simp [incident] at hit; simp [hit]
    | true => rw [constant i hit]; cases G.threadCell C a e <;> simp
  rw [eq,two]; omega

theorem sum_cells_degree {G : Graph} {C : G.Mask} (even : G.Even C) (v : G.Vertex) :
    nsum (G.threadRoots C) (fun a => G.degree (G.threadCell C a) v)=G.degree C v := by
  unfold degree
  change nsum _ (fun a => nsum G.edges _) = nsum G.edges _
  rw [nsum_swap]; apply nsum_congr; intro e _
  cases ec : C e with
  | false => simp [threadCell,ec,nsum_const]
  | true =>
    have eq (a : G.Edge) : G.threadCell C a e = decide (G.threadRoot e=a) := by simp [threadCell,ec,eq_comm]
    have nd : (G.threadRoots C).Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
    simp only [eq,decide_eq_true_eq,↓reduceIte]
    exact (nsum_pick (G.threadRoots C) nd (G.threadRoot e) (fun _ => G.incidences v e)).trans (ite_eq_left (root_present even ec))

theorem total_degree (G : Graph) (F : G.Mask) : nsum G.vertices (G.degree F)=2*G.size F := by
  have h := G.handshake F (fun _ => true)
  have noCut : G.crossing F (fun _ => true)=0 := by
    unfold crossing size; rw [List.filter_eq_nil_iff.mpr (by simp [cut])]; rfl
  simpa only [Bool.toNat_true,Nat.one_mul,internal,Bool.and_true,noCut,Nat.add_zero] using h

/-- Every proper thread class has at least two incidences at high-degree
    vertices. Counting these incidences bounds the number of classes. -/
theorem thread_count {G : Graph} {C : G.Mask} (circ : G.Circuit C) (minTwo : ∀ v, 2≤G.wholeDegree v)
    (high : 1 ≤ G.highCount) : (G.threadRoots C).length ≤ G.highCount := by
  let roots := G.threadRoots C
  by_cases small : roots.length ≤ 1
  · exact Nat.le_trans small high
  have even := circuit_even circ
  let heavy := fun v => decide (3 ≤ G.wholeDegree v)
  let weight := fun a => nsum G.vertices (fun v => (heavy v).toNat*G.degree (G.threadCell C a) v)
  have each (a : G.Edge) (mem : a ∈ roots) : 2 ≤ weight a := by
    let P := G.threadCell C a
    have sub : Submask P C := fun i h => ((Bool.and_eq_true _ _).mp h).1
    have notAll : P≠C := by
      intro equality
      have only (x : G.Edge) (h : x ∈ roots) : a=x := by
        obtain ⟨fixed,on⟩ := root_properties h
        have px : P x=true := equality ▸ on
        exact (of_decide_eq_true (((Bool.and_eq_true _ _).mp px).2)).trans fixed
      have nd : roots.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
      have count := nsum_const roots 1
      have all (x : G.Edge) (hx : x ∈ roots) : (if a=x then 1 else 0)=1 := by rw [only x hx]; simp
      have eq := nsum_congr roots all
      rw [nsum_pick roots nd a (fun _ => 1),ite_eq_left mem,nsum_const,Nat.one_mul] at eq
      omega
    have lowParity (v : G.Vertex) (h : heavy v=false) : G.degree P v%2=0 := by
      have notHi : ¬3 ≤ G.wholeDegree v := of_decide_eq_false h
      exact threadCell_low_degree even a v (by have := minTwo v; omega)
    have split (v : G.Vertex) : G.degree P v =
        (heavy v).toNat*G.degree P v+2*(if heavy v then 0 else G.degree P v/2) := by
      cases h : heavy v with
      | true => simp
      | false => have := lowParity v h; simp; omega
    have sum := nsum_congr G.vertices (fun v _ => split v)
    rw [G.total_degree,nsum_add,nsum_scale] at sum
    change 2*G.size P=weight a+2*_ at sum
    by_cases zero : weight a=0
    · have ep : G.Even P := (even_iff_degree ..).mpr (by
        intro v
        cases h : heavy v with
        | false => exact lowParity v h
        | true =>
          have lo := nsum_member (List.mem_finRange v) (fun u => (heavy u).toNat*G.degree P u)
          change _ ≤ weight a at lo; rw [zero,h] at lo; simp at lo; omega)
      exact False.elim (notAll (circuit_minimal circ sub ep (threadCell_positive mem)))
    · omega
  have sum := nsum_mono (xs:=roots) (f:=fun _ => 2) each
  rw [nsum_const] at sum
  have eq : nsum roots weight=nsum G.vertices (fun v => (heavy v).toNat*G.degree C v) := by
    unfold weight; rw [nsum_swap]
    simp only [nsum_scale,sum_cells_degree even,roots]
  have cap := nsum_mono (xs:=G.vertices) (f:=fun v => (heavy v).toNat*G.degree C v) (g:=fun v => 2*(heavy v).toNat) (by
    intro v _; have d := circ.2.1 v; cases heavy v <;> simp <;> omega)
  rw [nsum_scale,nsum_bool] at cap
  change _ ≤ 2*G.highCount at cap
  rw [eq] at sum
  change roots.length ≤ G.highCount; omega

end ShortestCycleCover.Graph
