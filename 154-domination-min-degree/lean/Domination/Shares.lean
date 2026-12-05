import Domination.Marks

namespace Domination

def Piece.squareNodes : Piece n → List (Fin n)
  | .cycle C => if C.len=4 then C.nodes else []
  | _ => []

variable {n : Nat} {G : SimpleGraph n} {D : List (Fin n)}

def squares (P : Pieces G D) : List (Fin n) := P.parts.flatMap Piece.squareNodes

theorem mem_squares (P : Pieces G D) (x : Fin n) :
    x ∈ squares P ↔ ∃ C : Cycle n, Piece.cycle C ∈ P.parts ∧ C.len=4 ∧ x ∈ C.nodes := by
  constructor
  · intro hx
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hx
    cases p with
    | isolate u => contradiction
    | edge u v => contradiction
    | cycle C =>
      by_cases h : C.len=4
      · exact ⟨C,hp,h,by simpa [Piece.squareNodes,h] using hx⟩
      · simp [Piece.squareNodes,h] at hx
  · rintro ⟨C,hp,h,hx⟩
    exact List.mem_flatMap.mpr ⟨.cycle C,hp,by simpa [Piece.squareNodes,h] using hx⟩

theorem square_on_cycle (P : Pieces G D) (C : Cycle n) (hp : Piece.cycle C ∈ P.parts) {x : Fin n} (hx : x ∈ C.nodes) :
    x ∈ squares P ↔ C.len=4 := by
  constructor
  · intro hs
    obtain ⟨C',hp',h4,hx'⟩ := (mem_squares P x).mp hs
    have eq := flatMap_unique P.parts Piece.nodes P.disjoint _ hp _ hp' x hx hx'
    cases eq
    exact h4
  · exact fun h => (mem_squares P x).mpr ⟨C,hp,h,hx⟩

def gShare (r : Row) := 4*r.params.b 3
def hShare (r : Row) := 12*(r.params.b 2-r.params.b 1)

def baseShare {G : SimpleGraph n} {D : List (Fin n)} (r : Row) (P : Pieces G D) (x : Fin n) :=
  if r = .four ∧ x ∈ squares P then 309
  else if r = .four ∧ whiteDegree G (white G D) x=2 then 294
  else gShare r

def share {G : SimpleGraph n} {D : List (Fin n)} (r : Row) (P : Pieces G D) (b x : Fin n) :=
  if whiteDegree G (white G D) x=0 then
    if b ∈ markedBlues r G D then 12*r.params.b 1 else 0
  else if b ∈ markedBlues r G D then hShare r else baseShare r P x

def charge {G : SimpleGraph n} {D : List (Fin n)} (r : Row) (P : Pieces G D) (x : Fin n) :=
  12*r.params.w + sumOver (blueNeighbors G D x) (share r P · x)

theorem baseShare_nonfour (r : Row) (P : Pieces G D) (hr : r ≠ .four) (x : Fin n) :
    baseShare r P x = gShare r := by simp [baseShare,hr]

private theorem ordinary_ceiling (r : Row) (j : Nat) (hj : j ≤ 3) : gShare r*j ≤ 12*r.params.b j := by
  have he (r : Row) : ∀ i : Fin 4, gShare r*i.val ≤ 12*r.params.b i.val := by cases r <;> decide +kernel
  exact he r ⟨j,by omega⟩

namespace Terminal
variable {r : Row} {G : SimpleGraph n} {D : List (Fin n)}

theorem square_third (s : Terminal .four G D) (P : Pieces G D) (C : Cycle n) (hp : Piece.cycle C ∈ P.parts)
    (len : C.len=4) (b : Fin n) (hb : covers G D b=true) (deg : whiteDegree G (white G D) b=3)
    (touch : 0 < (C.nodes.filter (G.adj b)).length) :
    (C.nodes.filter (G.adj b)).length=2 ∧ ∀ x ∈ (white G D).filter (G.adj b), x ∉ C.nodes →
      whiteDegree G (white G D) x=2 ∧ x ∉ squares P := by
  obtain ⟨two,rest⟩ := s.square_hits C (P.valid _ hp) len b hb deg touch
  refine ⟨two,?_⟩
  intro x hx hout
  refine ⟨rest x hx hout,?_⟩
  intro hsq
  obtain ⟨C',hp',len',hx'⟩ := (mem_squares P x).mp hsq
  have hm := List.mem_filter.mpr ⟨hx',(List.mem_filter.mp hx).2⟩
  have pos : 0 < (C'.nodes.filter (G.adj b)).length := List.length_pos_iff.mpr (fun he => by rw [he] at hm; contradiction)
  have two' := (s.square_hits C' (P.valid _ hp') len' b hb deg pos).1
  let L := C.nodes.filter (G.adj b)
  let R := C'.nodes.filter (G.adj b)
  have hn : (L++R).Nodup := by
    refine List.nodup_append.mpr ⟨List.filter_sublist.nodup C.nodup,List.filter_sublist.nodup C'.nodup,?_⟩
    intro a ha z hz eq
    subst z
    have he := flatMap_unique P.parts Piece.nodes P.disjoint _ hp _ hp' a (List.mem_filter.mp ha).1 (List.mem_filter.mp hz).1
    cases he
    exact hout hx'
  have sub : L++R ⊆ (white G D).filter (G.adj b) := by
    intro a ha
    obtain ha | ha := List.mem_append.mp ha
    · exact List.filter_subset _ (P.valid _ hp).1 ha
    · exact List.filter_subset _ (P.valid _ hp').1 ha
  have bad := hn.length_le_of_subset sub
  change (L++R).length ≤ whiteDegree G (white G D) b at bad
  simp only [List.length_append,L,R,two,two',deg] at bad
  omega

private theorem marked_budget (s : Terminal r G D) (P : Pieces G D) (b : Fin n)
    (hm : b ∈ markedBlues r G D) :
    sumOver ((white G D).filter (G.adj b)) (share r P b) ≤ 12*r.params.b (whiteDegree G (white G D) b) := by
  obtain ⟨x,hx,_,hb,hbx,cap⟩ := s.marked_origin hm
  obtain ⟨hxW,k0⟩ := (mem_isolates G D x).mp hx
  let N := (white G D).filter (G.adj b)
  have hn : N.Nodup := List.filter_sublist.nodup (white_nodup G D)
  have hxN : x ∈ N := List.mem_filter.mpr ⟨hxW,hbx⟩
  have hg : hShare r ≤ 12*r.params.b 1 := by cases r <;> decide
  have he := sumOver_congr N (f := share r P b) (g := fun u => hShare r + (if u=x then 12*r.params.b 1-hShare r else 0)) (by
    intro u hu
    by_cases eq : u=x
    · subst u; simp [share,k0,hm]; omega
    · have hpos : whiteDegree G (white G D) u≠0 := by
        intro h0
        exact eq (s.unique_isolate hb (List.mem_filter.mp hu).1 hxW h0 k0 (List.mem_filter.mp hu).2 hbx)
      simp [share,hpos,hm,eq])
  rw [sumOver_add,sumOver_const,single_sum N hn x hxN] at he
  change sumOver N _ ≤ 12*r.params.b N.length
  rw [he]
  have pos : 0 < N.length := List.length_pos_iff.mpr (fun eq => by rw [eq] at hxN; contradiction)
  change N.length ≤ 2 at cap
  have bounds (r : Row) : ∀ i : Fin 3, 0<i.val →
      hShare r*i.val+(12*r.params.b 1-hShare r) ≤ 12*r.params.b i.val := by cases r <;> decide +kernel
  exact bounds r ⟨N.length,by omega⟩ pos

private theorem square_budget (s : Terminal .four G D) (P : Pieces G D) (b : Fin n) (hb : covers G D b=true)
    (hm : b ∉ markedBlues .four G D) :
    sumOver ((white G D).filter (G.adj b)) (share .four P b) ≤ 12*Row.four.params.b (whiteDegree G (white G D) b) := by
  let N := (white G D).filter (G.adj b)
  have cap : N.length≤3 := s.blue_cap b hb
  have ge (z : Nat) (u : Fin n) (hz : baseShare .four P u ≤ z) : share .four P b u ≤ z := by
    simp only [share,hm,↓reduceIte]
    split <;> omega
  by_cases small : N.length≤2
  · have h := sumOver_le N (f := share .four P b) (g := fun _ => 309) (fun u _ => ge _ u (by
      unfold baseShare; split <;> first | decide | split <;> decide))
    rw [sumOver_const] at h
    have ar : ∀ i : Fin 3, 309*i.val ≤ 12*Row.four.params.b i.val := by decide
    exact Nat.le_trans h (ar ⟨N.length,by omega⟩)
  have deg : whiteDegree G (white G D) b=3 := by change N.length=3; omega
  by_cases touches : ∃ u ∈ N, u ∈ squares P
  · obtain ⟨z,hz,sz⟩ := touches
    obtain ⟨C,hp,len,hzC⟩ := (mem_squares P z).mp sz
    have hit := List.mem_filter.mpr ⟨hzC,(List.mem_filter.mp hz).2⟩
    have pos : 0 < (C.nodes.filter (G.adj b)).length := List.length_pos_iff.mpr (fun e => by rw [e] at hit; contradiction)
    obtain ⟨hits,third⟩ := s.square_third P C hp len b hb deg pos
    let K := N.filter (fun u => decide (u ∈ C.nodes))
    let O := N.filter (fun u => !decide (u ∈ C.nodes))
    have equal (u) : u ∈ K ↔ u ∈ C.nodes.filter (G.adj b) := by
      simp only [K,N,List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_,ha⟩,hc⟩; exact ⟨hc,ha⟩
      · rintro ⟨hc,ha⟩; exact ⟨⟨(P.valid _ hp).1 hc,ha⟩,hc⟩
    have nK : K.length=2 := by
      rw [← hits]
      exact Nat.le_antisymm ((List.filter_sublist.nodup (List.filter_sublist.nodup (white_nodup G D))).length_le_of_subset
        (fun u hu => (equal u).mp hu)) ((List.filter_sublist.nodup C.nodup).length_le_of_subset (fun u hu => (equal u).mpr hu))
    have nO : O.length=1 := by
      have hh := complementary_length N (fun u => decide (u ∈ C.nodes))
      change K.length+O.length=N.length at hh
      omega
    have left (u) (hu : u ∈ K) : share .four P b u ≤ 309 := by
      have hc := (List.mem_filter.mp ((equal u).mp hu)).1
      exact ge _ u (by simp [baseShare,(square_on_cycle P C hp hc).mpr len])
    have right (u) (hu : u ∈ O) : share .four P b u ≤ 294 := by
      obtain ⟨hN,hout⟩ := List.mem_filter.mp hu
      obtain ⟨h2,noSq⟩ := third u hN (by simpa using hout)
      exact ge _ u (by simp [baseShare,noSq,h2])
    have hl := sumOver_le K left
    have hr := sumOver_le O right
    rw [sumOver_const,nK] at hl
    rw [sumOver_const,nO] at hr
    change sumOver N _ ≤ _
    rw [sumOver_partition N (fun u => decide (u ∈ C.nodes)),deg]
    change sumOver K _+sumOver O _ ≤ 912
    omega
  · have lo (u) (hu : u ∈ N) : share .four P b u ≤ gShare .four := by
      have noSq : u ∉ squares P := fun hs => touches ⟨u,hu,hs⟩
      apply ge
      simp only [baseShare,noSq,and_false,↓reduceIte]
      split <;> decide
    have hh := sumOver_le N lo
    rw [sumOver_const] at hh
    exact Nat.le_trans hh (ordinary_ceiling .four N.length cap)

theorem blue_budget (s : Terminal r G D) (P : Pieces G D) (b : Fin n) (hb : covers G D b=true) :
    sumOver ((white G D).filter (G.adj b)) (share r P b) ≤ 12*r.params.b (whiteDegree G (white G D) b) := by
  by_cases hm : b ∈ markedBlues r G D
  · exact s.marked_budget P b hm
  by_cases four : r=.four
  · subst r
    exact s.square_budget P b hb hm
  · have ht := sumOver_le ((white G D).filter (G.adj b)) (f := share r P b) (g := fun _ => gShare r) (by
      intro u _
      simp only [share,hm,↓reduceIte,baseShare_nonfour r P four]
      split <;> omega)
    rw [sumOver_const] at ht
    exact Nat.le_trans ht (ordinary_ceiling r _ (s.blue_cap b hb))

end Terminal
end Domination
