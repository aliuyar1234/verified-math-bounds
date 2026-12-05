import Domination.Shares
import Domination.EdgeProfiles

namespace Domination

theorem potential_partition (P : Params) (G : SimpleGraph n) (D : List (Fin n)) :
    potential P G D = P.w*(white G D).length +
      sumOver (dominatedVertices G D) (fun b => P.b (whiteDegree G (white G D) b)) := by
  let W := white G D
  let B := dominatedVertices G D
  have he := sumOver_partition (List.finRange n) (covers G D) (weight P G W)
  change potential P G D = sumOver B (weight P G W) + sumOver W (weight P G W) at he
  have wb (b) (hb : b ∈ B) : weight P G W b = P.b (whiteDegree G W b) := by
    have hc := (List.mem_filter.mp hb).2
    have hn : b ∉ W := by rw [mem_white,hc]; decide
    simp [weight,hn]
  have ww (x) (hx : x ∈ W) : weight P G W x = P.w := by simp [weight,hx]
  rw [sumOver_congr B wb,sumOver_congr W ww,sumOver_const,Nat.add_comm] at he
  exact he

namespace Terminal
variable {r : Row} {G : SimpleGraph n} {D : List (Fin n)}

theorem total_charge (s : Terminal r G D) (P : Pieces G D) :
    sumOver P.parts (fun p => sumOver p.nodes (charge r P)) ≤ 12*potential r.params G D := by
  rw [← sumOver_flatMap, sumOver_eq_of_mem _ _ P.disjoint (white_nodup G D) P.exhaustive]
  let W := white G D
  let B := dominatedVertices G D
  let pay (x b : Fin n) := if G.adj x b then share r P b x else 0
  have eb (x : Fin n) : sumOver (blueNeighbors G D x) (share r P · x) = sumOver B (pay x) :=
    sumOver_filter _ _ _
  have ew (b : Fin n) : sumOver W (pay · b) = sumOver (W.filter (G.adj b)) (share r P b) := by
    rw [sumOver_filter]
    apply sumOver_congr
    intro x _
    simp only [pay,G.symm x b]
  have budget := sumOver_le B (fun b hb => s.blue_budget P b (List.mem_filter.mp hb).2)
  rw [sumOver_mul] at budget
  change sumOver W (fun x => 12*r.params.w + sumOver (blueNeighbors G D x) (share r P · x)) ≤ _
  rw [sumOver_add,sumOver_const,sumOver_congr W (fun x _ => eb x),sumOver_swap,
      sumOver_congr B (fun b _ => ew b),potential_partition,Nat.mul_add,← Nat.mul_assoc]
  exact Nat.add_le_add_left budget _

theorem isolate_paid (s : Terminal r G D) (P : Pieces G D) (x : Fin n) (valid : (Piece.isolate x).Valid G D) :
    12*r.params.T ≤ charge r P x := by
  have hi := (mem_isolates G D x).mpr valid
  let M := marks r G D x
  have hM : M.Nodup := (List.take_sublist _ _).nodup (blueNeighbors_nodup G D x)
  have he := sumOver_subset M (blueNeighbors G D x) hM (blueNeighbors_nodup G D x) (List.take_subset _ _)
    (share r P · x)
  have val (b) (hb : b ∈ M) : share r P b x = 12*r.params.b 1 := by
    have marked : b ∈ markedBlues r G D := List.mem_flatMap.mpr ⟨x,hi,hb⟩
    simp [share,valid.2,marked]
  rw [sumOver_congr M val,sumOver_const,show M.length=r.params.d from s.marks_length hi] at he
  have h : 12*r.params.T ≤ 12*r.params.w+12*r.params.b 1*r.params.d := by cases r <;> decide +kernel
  unfold charge
  omega

private def cycleShare (r : Row) (L : Nat) :=
  if r=.four then (if L=4 then 309 else 294)
  else if L=4 ∨ L=7 then gShare r else hShare r

theorem cycle_paid (s : Terminal r G D) (P : Pieces G D) (C : Cycle n) (hp : Piece.cycle C ∈ P.parts) :
    12*r.params.T*((C.len+2)/3) ≤ sumOver C.nodes (charge r P) := by
  have valid := P.valid _ hp
  have floor (u) (hu : u ∈ C.nodes) (b) (hb : b ∈ blueNeighbors G D u) :
      cycleShare r C.len ≤ share r P b u := by
    obtain ⟨hdom,hub⟩ := (mem_blueNeighbors G D u b).mp hb
    have ku := valid.2.2 u hu
    have nonzero : whiteDegree G (white G D) u≠0 := by omega
    by_cases sep : C.len=4 ∨ C.len=7
    · have unmarked : b ∉ markedBlues r G D := by
        intro hm
        obtain ⟨x,hx,_,_,hbx,_⟩ := s.marked_origin hm
        obtain ⟨hw,k0⟩ := (mem_isolates G D x).mp hx
        have no := s.no_special_cycle C valid sep hw k0 hdom hbx hu
        have := (G.symm b u).trans hub
        simp_all
      simp only [share,nonzero,unmarked,↓reduceIte]
      by_cases four : r=.four
      · subst r
        simp [cycleShare,baseShare,(square_on_cycle P C hp hu),ku]
      · simp [cycleShare,baseShare_nonfour r P four,four,sep]
    · have nonfour : r≠.four := by
        intro hr
        subst r
        exact sep (s.cycle_four_or_seven C valid)
      have hh : hShare r ≤ gShare r := by cases r <;> decide +kernel
      by_cases mark : b ∈ markedBlues r G D <;>
        simp [cycleShare,nonfour,sep,share,nonzero,mark,baseShare_nonfour r P nonfour,hh]
  let unit := 12*r.params.w+cycleShare r C.len*(r.params.d-2)
  have atNode (u) (hu : u ∈ C.nodes) : unit ≤ charge r P u := by
    have he := sumOver_le (blueNeighbors G D u) (f := fun _ => cycleShare r C.len) (floor u hu)
    rw [sumOver_const] at he
    have cnt := s.blue_count u
    rw [valid.2.2 u hu] at cnt
    exact Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left _ cnt) he) _
  have budget := sumOver_le C.nodes atNode
  rw [sumOver_const,C.length_nodes] at budget
  apply Nat.le_trans _ budget
  unfold unit
  by_cases lens : C.len=4 ∨ C.len=7
  · obtain h | h := lens <;> rw [h] <;> cases r <;> decide +kernel
  · have notFour : r≠.four := by intro e; subst r; exact lens (s.cycle_four_or_seven C valid)
    have h4 : C.len≠4 := fun e => lens (Or.inl e)
    have h7 : C.len≠7 := fun e => lens (Or.inr e)
    have ratio := cycle_cost_ratio C.len C.large h4 h7
    simp only [cycleShare,notFour,lens,↓reduceIte]
    cases r with
    | four => contradiction
    | five => change 74496*((C.len+2)/3) ≤ 30252*C.len; omega
    | six => change 6336000*((C.len+2)/3) ≤ 2558880*C.len; omega

private theorem endpoint_floor (s : Terminal r G D) (P : Pieces G D) (u : Fin n)
    (ku : whiteDegree G (white G D) u=1) :
    12*r.params.w+hShare r*markedHits r G D u+gShare r*(r.params.d-1-markedHits r G D u) ≤ charge r P u := by
  let R := retained r G D u
  let mark (b : Fin n) := decide (b ∈ markedBlues r G D)
  have ns : u ∉ squares P := by
    intro h
    obtain ⟨C,hc,_,hu⟩ := (mem_squares P u).mp h
    have := (P.valid _ hc).2.2 u hu
    omega
  have floor (b : Fin n) : share r P b u = if mark b then hShare r else gShare r := by
    by_cases hb : b ∈ markedBlues r G D <;> simp [share,baseShare,ku,ns,hb,mark]
  have used := sumOver_subset R (blueNeighbors G D u) ((List.take_sublist _ _).nodup (blueNeighbors_nodup G D u))
    (blueNeighbors_nodup G D u) (List.take_subset _ _) (share r P · u)
  rw [sumOver_partition R mark] at used
  rw [sumOver_congr _ (fun b hb => show share r P b u=hShare r from by rw [floor,(List.mem_filter.mp hb).2]; rfl),
      sumOver_congr (R.filter (fun b => !mark b)) (fun b hb => show share r P b u=gShare r from by
        have hn : mark b = false := by simpa using (List.mem_filter.mp hb).2
        rw [floor,hn]; rfl),sumOver_const,sumOver_const] at used
  have he := complementary_length R mark
  change markedHits r G D u + _ = _ at he
  change _*(markedHits r G D u)+_ ≤ _ at used
  rw [show R.length=r.params.d-1 from s.retained_length ku] at he
  have rem : (R.filter fun b => !mark b).length=r.params.d-1-markedHits r G D u := by omega
  rw [rem] at used
  unfold charge
  omega

theorem edge_paid (s : Terminal r G D) (P : Pieces G D) {u v : Fin n} (valid : (Piece.edge u v).Valid G D) :
    let samples := Counting.outcomes (markedRows r G D)
    12*r.params.T*samples.countP (edgeRepair r G D u v) ≤
      (charge r P u+charge r P v)*samples.length := by
  let a := markedHits r G D u
  let b := markedHits r G D v
  have cap (x) (hx : whiteDegree G (white G D) x=1) : markedHits r G D x ≤ r.params.d-1 := by
    rw [← s.retained_length hx]
    exact List.filter_sublist.length_le
  have ca := cap u valid.2.2.2.1
  have cb := cap v valid.2.2.2.2
  have hu := s.endpoint_floor P u valid.2.2.2.1
  have hv := s.endpoint_floor P v valid.2.2.2.2
  have algebra (r : Row) (a b : Nat) (ca : a≤r.params.d-1) (cb : b≤r.params.d-1) :
      4*(6*r.params.w+3*(a+b)*(r.params.b 2-r.params.b 1)+(2*(r.params.d-1)-(a+b))*r.params.b 3) =
       (12*r.params.w+hShare r*a+gShare r*(r.params.d-1-a))+
       (12*r.params.w+hShare r*b+gShare r*(r.params.d-1-b)) := by
    cases r <;> simp [gShare,hShare,Row.params] at * <;> omega
  let samples := Counting.outcomes (markedRows r G D)
  have expect := Nat.mul_le_mul_left 4 (s.edge_count_cost valid)
  change 4*(3*r.params.T*samples.countP _) ≤ 4*((6*r.params.w+3*(a+b)*(r.params.b 2-r.params.b 1)+
    (2*(r.params.d-1)-(a+b))*r.params.b 3)*samples.length) at expect
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc,algebra r a b ca cb] at expect
  exact Nat.le_trans expect (Nat.mul_le_mul_right _ (Nat.add_le_add hu hv))

end Terminal
end Domination
