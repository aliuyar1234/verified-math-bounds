import Domination.Squares
import Domination.EdgeExpectation

namespace Domination

theorem sumOver_flatMap (l : List α) (f : α → List β) (g : β → Nat) :
    sumOver (l.flatMap f) g = sumOver l (fun x => sumOver (f x) g) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [sumOver_append,ih]

theorem sumOver_map (l : List α) (f : α → β) (g : β → Nat) :
    sumOver (l.map f) g = sumOver l (fun x => g (f x)) := by simp [sumOver,List.map_map,Function.comp_def]

theorem sumOver_eq_of_mem [DecidableEq α] (l s : List α) (hl : l.Nodup) (hs : s.Nodup)
    (mem : ∀ x, x ∈ l ↔ x ∈ s) (f : α → Nat) : sumOver l f = sumOver s f :=
  Nat.le_antisymm (sumOver_subset l s hl hs (fun x hx => (mem x).mp hx) f)
    (sumOver_subset s l hs hl (fun x hx => (mem x).mpr hx) f)

theorem flatMap_unique (l : List α) (f : α → List β) (h : (l.flatMap f).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, ∀ x ∈ f a, x ∈ f b → a=b := by
  induction l with
  | nil => simp
  | cons u us ih =>
    obtain ⟨_,nd,hsep⟩ := List.nodup_append.mp h
    intro a ha b hb x hxa hxb
    obtain e1 | h1 := List.mem_cons.mp ha <;> obtain e2 | h2 := List.mem_cons.mp hb
    · exact e1.trans e2.symm
    · subst a
      exact False.elim (hsep x hxa x (List.mem_flatMap.mpr ⟨b,h2,hxb⟩) rfl)
    · subst b
      exact False.elim (hsep x hxb x (List.mem_flatMap.mpr ⟨a,h1,hxa⟩) rfl)
    · exact ih nd a h1 b h2 x hxa hxb

def isolates (G : SimpleGraph n) (D : List (Fin n)) :=
  (white G D).filter (fun x => decide (whiteDegree G (white G D) x=0))

theorem mem_isolates (G : SimpleGraph n) (D : List (Fin n)) (x : Fin n) :
    x ∈ isolates G D ↔ x ∈ white G D ∧ whiteDegree G (white G D) x=0 := by
  simp only [isolates,List.mem_filter,decide_eq_true_eq]

def marks (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (x : Fin n) :=
  (blueNeighbors G D x).take r.params.d

def markedRows (r : Row) (G : SimpleGraph n) (D : List (Fin n)) :=
  (isolates G D).map (marks r G D)

def markedBlues (r : Row) (G : SimpleGraph n) (D : List (Fin n)) :=
  (isolates G D).flatMap (marks r G D)

def retained (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (u : Fin n) :=
  (blueNeighbors G D u).take (r.params.d-1)

theorem mark_neighbor {r : Row} {G : SimpleGraph n} {D : List (Fin n)} {x b : Fin n}
    (h : b ∈ marks r G D x) : covers G D b=true ∧ G.adj b x=true := by
  obtain ⟨hc,ha⟩ := (mem_blueNeighbors G D x b).mp (List.mem_of_mem_take h)
  exact ⟨hc,(G.symm b x).trans ha⟩

theorem retained_neighbor {r : Row} {G : SimpleGraph n} {D : List (Fin n)} {x b : Fin n}
    (h : b ∈ retained r G D x) : covers G D b=true ∧ G.adj b x=true := by
  obtain ⟨hc,ha⟩ := (mem_blueNeighbors G D x b).mp (List.mem_of_mem_take h)
  exact ⟨hc,(G.symm b x).trans ha⟩

namespace Terminal
variable {r : Row} {G : SimpleGraph n} {D : List (Fin n)}

theorem marks_length (s : Terminal r G D) {x : Fin n} (hx : x ∈ isolates G D) :
    (marks r G D x).length=r.params.d := by
  have hh := s.blue_count x
  rw [(mem_isolates G D x).mp hx |>.2,Nat.sub_zero] at hh
  simp [marks, Nat.min_eq_left hh]

theorem rows_length (s : Terminal r G D) (row) (hr : row ∈ markedRows r G D) : row.length = r.params.d := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact s.marks_length hx

theorem marked_origin (s : Terminal r G D) {b : Fin n} (hm : b ∈ markedBlues r G D) :
    ∃ x ∈ isolates G D, b ∈ marks r G D x ∧ covers G D b=true ∧ G.adj b x=true ∧
      whiteDegree G (white G D) b ≤ 2 := by
  obtain ⟨x,hx,hb⟩ := List.mem_flatMap.mp hm
  obtain ⟨hc,ha⟩ := mark_neighbor hb
  obtain ⟨hw,k0⟩ := (mem_isolates G D x).mp hx
  exact ⟨x,hx,hb,hc,ha,s.isolate_cap hc hw k0 ha⟩

theorem marked_nodup (s : Terminal r G D) : (markedBlues r G D).Nodup := by
  suffices general : ∀ I : List (Fin n), I.Nodup → I ⊆ isolates G D → (I.flatMap (marks r G D)).Nodup by
    exact general _ (List.filter_sublist.nodup (white_nodup G D)) (fun _ h => h)
  intro I
  induction I with
  | nil => simp
  | cons x xs ih =>
    intro nd sub
    have nd' := List.nodup_cons.mp nd
    apply List.nodup_append.mpr
    refine ⟨(List.take_sublist _ _).nodup (blueNeighbors_nodup G D x),
      ih nd'.2 (fun z hz => sub (List.mem_cons_of_mem _ hz)),?_⟩
    intro b hb c hc eq
    subst c
    obtain ⟨z,hz,hb'⟩ := List.mem_flatMap.mp hc
    have hxI := (mem_isolates G D x).mp (sub (by simp))
    have hzI := (mem_isolates G D z).mp (sub (List.mem_cons_of_mem _ hz))
    have he := s.unique_isolate (mark_neighbor hb).1 hxI.1 hzI.1 hxI.2 hzI.2 (mark_neighbor hb).2 (mark_neighbor hb').2
    exact nd'.1 (he ▸ hz)

theorem retained_length (s : Terminal r G D) {u : Fin n} (hu : whiteDegree G (white G D) u=1) :
    (retained r G D u).length=r.params.d-1 := by
  have hh := s.blue_count u
  rw [hu] at hh
  simp [retained,Nat.min_eq_left hh]

end Terminal
end Domination
