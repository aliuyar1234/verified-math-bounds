import Domination.Discharge

namespace Domination

theorem outcome_spec {rows : List (List α)} {σ : List α} (sample : σ ∈ Counting.outcomes rows) :
    σ.length=rows.length ∧ (∀ row ∈ rows, ∃ b ∈ σ, b ∈ row) ∧ (∀ b ∈ σ, ∃ row ∈ rows, b ∈ row) := by
  induction rows generalizing σ with
  | nil =>
    have eq : σ=[] := List.mem_singleton.mp sample
    simp [eq]
  | cons row rest ih =>
    obtain ⟨b,hb,hσ⟩ := List.mem_flatMap.mp sample
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hσ
    obtain ⟨len,all,only⟩ := ih ht
    refine ⟨by simp [len],?_,?_⟩
    · intro R hR
      obtain eq | hr := List.mem_cons.mp hR
      · exact ⟨b,by simp,eq ▸ hb⟩
      · obtain ⟨u,hu,hur⟩ := all R hr
        exact ⟨u,List.mem_cons_of_mem _ hu,hur⟩
    · intro u hu
      obtain eq | hu := List.mem_cons.mp hu
      · exact ⟨row,by simp,eq ▸ hb⟩
      · obtain ⟨R,hr,hu⟩ := only u hu
        exact ⟨R,List.mem_cons_of_mem _ hr,hu⟩

def additions (r : Row) (G : SimpleGraph n) (D σ : List (Fin n)) : Piece n → List (Fin n)
  | .isolate _ => []
  | .edge u v => if edgeRepair r G D u v σ then [u] else []
  | .cycle C => C.cover

def isolateCost : Piece n → Nat
  | .isolate _ => 1
  | _ => 0

def completionCost (r : Row) (G : SimpleGraph n) (D σ : List (Fin n)) (p : Piece n) :=
  isolateCost p + (additions r G D σ p).length

theorem isolate_count (P : Pieces G D) : sumOver P.parts isolateCost=(isolates G D).length := by
  let f (x : Fin _) := if whiteDegree G (white G D) x=0 then 1 else 0
  have he (p) (hp : p ∈ P.parts) : isolateCost p = sumOver p.nodes f := by
    have h := P.valid p hp
    cases p with
    | isolate x => simp [isolateCost,Piece.nodes,f,h.2]
    | edge u v => simp [isolateCost,Piece.nodes,f,h.2.2.2.1,h.2.2.2.2]
    | cycle C =>
      have hz := sumOver_congr C.nodes (f := f) (g := fun _ => 0) (by intro x hx; simp [f,h.2.2 x hx])
      change 0=sumOver C.nodes f
      simp [hz,sumOver_const]
  rw [sumOver_congr P.parts he,← sumOver_flatMap,sumOver_eq_of_mem _ _ P.disjoint (white_nodup G D) P.exhaustive]
  have hi := sumOver_indicator (white G D) (fun x => decide (whiteDegree G (white G D) x=0)) 1
  simpa only [f,isolates,decide_eq_true_eq,Nat.mul_one] using hi

theorem length_flatMap_cost (ps : List α) (f : α → List β) :
    (ps.flatMap f).length=sumOver ps (fun p => (f p).length) := List.length_flatMap

namespace Terminal
variable {r : Row} {G : SimpleGraph n} {D : List (Fin n)}

theorem component_cost (s : Terminal r G D) (P : Pieces G D) (p : Piece n) (hp : p ∈ P.parts) :
    let samples := Counting.outcomes (markedRows r G D)
    (12*r.params.T)*sumOver samples (fun σ => completionCost r G D σ p) ≤
      sumOver p.nodes (charge r P)*samples.length := by
  let samples := Counting.outcomes (markedRows r G D)
  have valid := P.valid p hp
  cases p with
  | isolate u =>
    change _*sumOver samples (fun _ => 1) ≤ sumOver [u] _*_
    rw [sumOver_const,Nat.one_mul,sumOver_cons,sumOver_nil,Nat.add_zero]
    exact Nat.mul_le_mul_right _ (s.isolate_paid P u valid)
  | cycle C =>
    obtain ⟨hcost,_,_⟩ := C.cover_spec G valid.2.1
    change _ * sumOver samples (fun _ => 0+C.cover.length) ≤ _
    rw [Nat.zero_add,sumOver_const,hcost,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (s.cycle_paid P C hp)
  | edge u v =>
    have he (σ : List (Fin n)) : completionCost r G D σ (.edge u v) =
        if edgeRepair r G D u v σ then 1 else 0 := by
      cases h : edgeRepair r G D u v σ <;> simp [completionCost,isolateCost,additions,h]
    have hsum : sumOver samples (fun σ => completionCost r G D σ (.edge u v)) =
        samples.countP (edgeRepair r G D u v) := by
      rw [sumOver_congr samples (fun σ _ => he σ),sumOver_indicator,List.countP_eq_length_filter,Nat.mul_one]
    change _ * sumOver samples _ ≤ sumOver [u,v] _*_
    rw [hsum,sumOver_cons,sumOver_cons,sumOver_nil,Nat.add_zero]
    exact s.edge_paid P valid

theorem completion (s : Terminal r G D) (P : Pieces G D) :
    ∃ A : List (Fin n), (∀ u ∈ A, u ∉ D) ∧ (∀ u ∈ white G D, covers G A u=true) ∧
      r.params.T*A.length ≤ potential r.params G D := by
  let rows := markedRows r G D
  let samples := Counting.outcomes rows
  have len := Counting.number_outcomes rows _ s.rows_length
  have pos : 0<r.params.d := by cases r <;> decide
  have nonempty : samples≠[] := List.length_pos_iff.mp (by rw [show samples.length=_ from len]; exact Nat.pow_pos pos)
  obtain ⟨σ,hσ,hcost⟩ := Counting.affordable_completion samples P.parts nonempty
    (completionCost r G D) (fun p => sumOver p.nodes (charge r P)) (12*r.params.T) (s.component_cost P)
  obtain ⟨size,hit,only⟩ := outcome_spec hσ
  let A := σ ++ P.parts.flatMap (additions r G D σ)
  have inside (b) (hb : b ∈ σ) : b ∈ markedBlues r G D := by
    obtain ⟨row,hr,hm⟩ := only b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact List.mem_flatMap.mpr ⟨x,hx,hm⟩
  have inMove (p) (hp : p ∈ P.parts) {x} (hx : x ∈ additions r G D σ p) : x ∈ A :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,hx⟩)
  have σsub : σ ⊆ A := fun _ h => List.mem_append_left _ h
  refine ⟨A,?_,?_,?_⟩
  · intro x hx
    obtain inσ | extra := List.mem_append.mp hx
    · obtain ⟨y,hy,_,_,ha,_⟩ := s.marked_origin (inside x inσ)
      exact white_incident G D x (mem_positive_degree G _ x y ((mem_isolates G D y).mp hy).1 ha)
    · obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp extra
      have valid := P.valid _ hp
      cases p with
      | isolate u => contradiction
      | edge u v =>
        cases he : edgeRepair r G D u v σ with
        | false => simp [additions,he] at hm
        | true =>
          have eq : x=u := by simpa [additions,he] using hm
          exact fresh_white G D x (eq ▸ valid.1)
      | cycle C => exact fresh_white G D x (valid.1 ((C.cover_spec G valid.2.1).2.1 hm))
  · intro x hx
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp ((P.exhaustive x).mpr hx)
    have valid := P.valid _ hp
    cases p with
    | isolate u =>
      have ex := List.mem_singleton.mp hm
      subst x
      have hi := (mem_isolates G D u).mpr valid
      have row : marks r G D u ∈ rows := List.mem_map.mpr ⟨u,hi,rfl⟩
      obtain ⟨b,hb,hm⟩ := hit _ row
      exact (covers_iff _ _ _).mpr (Or.inr ⟨b,σsub hb,(mark_neighbor hm).2⟩)
    | edge u v =>
      have uv : x=u ∨ x=v := by simpa [Piece.nodes] using hm
      cases repair : edgeRepair r G D u v σ
      · have both : σ.any (keptAt r G D u)=true ∧ σ.any (keptAt r G D v)=true := by
          simpa [edgeRepair] using repair
        obtain eu | ev := uv
        · obtain ⟨b,hb,hm⟩ := List.any_eq_true.mp both.1
          exact (covers_iff _ _ _).mpr (Or.inr ⟨b,σsub hb,eu ▸ (retained_neighbor (of_decide_eq_true hm)).2⟩)
        · obtain ⟨b,hb,hm⟩ := List.any_eq_true.mp both.2
          exact (covers_iff _ _ _).mpr (Or.inr ⟨b,σsub hb,ev ▸ (retained_neighbor (of_decide_eq_true hm)).2⟩)
      · have hA := inMove _ hp (show u ∈ additions r G D σ (.edge u v) by simp [additions,repair])
        obtain eu | ev := uv
        · exact (covers_iff _ _ _).mpr (Or.inl (eu ▸ hA))
        · exact (covers_iff _ _ _).mpr (Or.inr ⟨u,hA,ev ▸ valid.2.2.1⟩)
    | cycle C =>
      have h := (covers_iff _ _ _).mp ((C.cover_spec G valid.2.1).2.2 x hm)
      obtain inC | ⟨b,hb,ha⟩ := h
      · exact (covers_iff _ _ _).mpr (Or.inl (inMove _ hp inC))
      · exact (covers_iff _ _ _).mpr (Or.inr ⟨b,inMove _ hp hb,ha⟩)
  · have eq : A.length=sumOver P.parts (completionCost r G D σ) := by
      unfold A completionCost
      rw [List.length_append,length_flatMap_cost,sumOver_add,isolate_count,size]
      simp [rows,markedRows]
    rw [← eq, Nat.mul_assoc] at hcost
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans hcost (s.total_charge P)) (by decide)

end Terminal

theorem potential_zero_of_completion (r : Row) (G : SimpleGraph n) (D A : List (Fin n))
    (cover : ∀ x ∈ white G D, covers G A x=true) : potential r.params G (A++D)=0 := by
  have he : white G (A++D)=[] := by
    rw [white_append]
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [cover x hx]
  have hz : weight r.params G [] = fun _ => 0 := by
    funext x
    simp [weight,whiteDegree,r.blue_zero]
  change sumOver _ (weight _ G (white G (A++D)))=0
  rw [he,hz,sumOver_const,Nat.zero_mul]

theorem good_move_exists (r : Row) (G : SimpleGraph n) (hmin : ∀ x, r.params.d ≤ degree G x)
    (D : List (Fin n)) (hD : D.Nodup) (hne : white G D ≠ []) : ∃ A, GoodMove r.params G D A := by
  apply Classical.byContradiction
  intro neg
  have s : Terminal r G D := ⟨hmin,hD,fun A h => neg ⟨A,h⟩⟩
  obtain ⟨P⟩ := pieces_of_no_move r G D hD hmin s.stuck
  obtain ⟨A,fresh,cover,price⟩ := s.completion P
  have aNe : A≠[] := by
    intro e
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
    have hc := cover x hx
    simp [e,covers] at hc
  exact neg ⟨support A,good_support r G D A hD aNe fresh (by rw [potential_zero_of_completion r G D A cover,Nat.zero_add]; exact price)⟩

end Domination
