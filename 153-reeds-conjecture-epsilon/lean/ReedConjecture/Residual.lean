import ReedConjecture.Critical
namespace Reed.Critical
open Reed.Hall Reed.Matching Classical
noncomputable section
attribute [local instance] propDecidable

/-- Edges of the original graph, whose complement is Q on distinct vertices. -/
def conflict (Q : Graph) (x y : Nat) := x ≠ y ∧ ¬Q.adj x y

theorem image_card_le (cs : List Nat) (cd : cs.Nodup) (xs : List Nat)
    (s : Nat → Prop) (f : Nat → Nat) :
    card cs (fun c => ∃ x ∈ xs, s x ∧ f x = c) ≤ card xs s := by
  induction xs with
  | nil => simp [card]
  | cons x xs ih =>
    let A := fun c => ∃ y ∈ xs, s y ∧ f y = c
    let B := fun c => s x ∧ f x = c
    have H : card cs (fun c => ∃ y ∈ x::xs, s y ∧ f y = c) = card cs (fun c => A c ∨ B c) := by
      apply card_congr
      intro c _
      dsimp [A,B]
      simp only [List.mem_cons]
      grind
    rw [H,card_union,card_cons]
    by_cases sx : s x
    · have h : card cs (fun c => B c ∧ ¬ A c) ≤ 1 := by
        have h := card_mono (u := cs) (s := fun c => B c ∧ ¬ A c) (t := (· = f x)) (fun _ _ h => h.1.2.symm)
        rw [card_single cd] at h
        split at h <;> omega
      exact Nat.add_le_add ih (by simpa [sx] using h)
    · have z := (card_zero (u := cs) (s := fun c => B c ∧ ¬A c)).mpr (fun _ _ h => sx h.1.1)
      simpa [z,sx] using ih

theorem cardinal_restrict (xs vs : List Nat) (xd : xs.Nodup) (vd : vs.Nodup)
    (sub : ∀ v ∈ vs, v ∈ xs) (p : Nat → Prop) :
    card xs (fun v => v ∈ vs ∧ p v) = card vs p := by
  induction vs with
  | nil => simp [card]
  | cons a vs ih =>
    obtain ⟨av,nd⟩ := List.nodup_cons.mp vd
    have hx := sub a (.head _)
    have ht := ih nd (fun x h => sub x (.tail _ h))
    let S := fun v => v ∈ vs ∧ p v
    let A := fun v => v = a ∧ p v
    have eq : card xs (fun v => v ∈ a::vs ∧ p v) = card xs (fun v => S v ∨ A v) := by
      apply card_congr
      intro v _
      simp [S,A,List.mem_cons]; grind
    rw [eq,card_union,card_cons]
    have hS : card xs S = card vs p := ht
    rw [hS]
    congr 1
    by_cases ha : p a
    · have heq : card xs (fun x => A x ∧ ¬ S x) = card xs (· = a) := by
        apply card_congr
        intro x _
        dsimp [S,A]
        grind
      simp [heq,card_single xd,hx,ha]
    · have h0 := (card_zero (u := xs) (s := fun x => A x ∧ ¬S x)).mpr
          (fun x _ h => ha (h.1.1 ▸ h.1.2))
      simp [h0,ha]

def colouring (Q : Graph) (U cs : List Nat) (s : Nat → Prop) :=
  ∃ f : Nat → Nat, (∀ x ∈ U, s x → f x ∈ cs) ∧
    ∀ x ∈ U, ∀ y ∈ U, s x → s y → conflict Q x y → f x ≠ f y

/-- Vertex-minimal non-colourability in the original palette, at its ambient degree scale. -/
theorem critical_residual (Q : Graph) (U cs : List Nat) (ud : U.Nodup) (cd : cs.Nodup)
    (D E : Nat) (size : D+1 = E+cs.length)
    (maxDegree : ∀ x ∈ U, card U (conflict Q x) ≤ D)
    (noncolour : ¬ colouring Q U cs (fun _ => True))
    (minimal : ∀ x ∈ U, colouring Q U cs (· ≠ x)) : Residual Q U E := by
  intro vs vd ne sub
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil vs ne
  obtain ⟨f,fin,fp⟩ := minimal a (sub a ha)
  let outside := fun x y => y ∉ vs ∧ conflict Q x y
  let used := fun x c => ∃ y ∈ U, outside x y ∧ f y = c
  let R := fun x c => ¬used x c
  refine ⟨cs,R,cd,?_,?_⟩
  · intro x hx
    have Dbound := maxDegree x (sub x hx)
    have old := image_card_le cs cd U (outside x) f
    have halves := card_difference U (conflict Q x) (· ∈ vs)
    have inside : card U (fun v => conflict Q x v ∧ v ∈ vs) = card vs (conflict Q x) := by
      rw [← cardinal_restrict U vs ud vd sub]
      apply card_congr
      grind
    have outCard : card U (fun v => conflict Q x v ∧ v ∉ vs) = card U (outside x) := by
      apply card_congr
      intro y _
      dsimp [outside]
      grind
    rw [inside,outCard] at halves
    have comp : card vs (conflict Q x) + degree Q vs x + 1 = vs.length := by
      have split := card_difference vs (fun _ => True) (· = x)
      have all : card vs (fun _ => True) = vs.length := by simp [card]
      have one : card vs (fun y => True ∧ y = x) = 1 := by
        simp [card_single vd,hx]
      rw [all,one] at split
      have eq := card_difference vs (fun y => True ∧ ¬y = x) (Q.adj x)
      have q : card vs (fun y => (True ∧ ¬y=x) ∧ Q.adj x y) = degree Q vs x := by
        apply card_congr
        intro y _
        have := Q.loopless x
        grind
      have h : card vs (fun y => (True ∧ ¬y=x) ∧ ¬Q.adj x y) = card vs (conflict Q x) := by
        apply card_congr
        intro y _
        unfold conflict
        grind
      rw [q,h] at eq
      omega
    let avail := listSize cs R (fun _ => True) x
    have col : card cs (used x)+avail = cs.length := by
      have hh := card_difference cs (fun _ => True) (used x)
      have all : card cs (fun _ => True) = cs.length := by simp [card]
      rw [all] at hh
      have eq := card_congr (u := cs) (s := fun c => True ∧ used x c) (t := used x) (by simp)
      rw [eq] at hh
      exact hh
    change card cs (used x) ≤ card U (outside x) at old
    change _ ≤ E+degree Q vs x+avail
    omega
  · rintro ⟨g,gin,gp⟩
    apply noncolour
    refine ⟨fun x => if x ∈ vs then g x else f x,?_,?_⟩
    · intro x hx _
      by_cases h : x ∈ vs
      · simpa [h] using (gin x h).1
      · simpa [h] using fin x hx (fun e => h (e ▸ ha))
    · intro x hx y hy _ _ adj eq
      by_cases xv : x ∈ vs <;> by_cases yv : y ∈ vs <;> simp [xv,yv] at eq
      · exact (gp x xv y yv eq).elim adj.1 adj.2
      · exact (gin x xv).2 ⟨y,hy,⟨yv,adj⟩,eq.symm⟩
      · exact (gin y yv).2 ⟨x,hx,⟨xv,⟨Ne.symm adj.1,fun rev => adj.2 (Q.symm rev)⟩⟩,eq⟩
      · exact fp x hx y hy (fun e => xv (e ▸ ha)) (fun e => yv (e ▸ ha)) adj eq
end
end Reed.Critical
