import Init
namespace Reed.Hall
noncomputable section
open Classical
attribute [local instance] propDecidable

/-- Count a predicate on a fixed list. The public theorem requires both ground lists duplicate-free. -/
def card (u : List Nat) (s : Nat → Prop) : Nat := u.countP (fun x => decide (s x))

theorem card_cons (x : Nat) (u : List Nat) (s : Nat → Prop) :
    card (x::u) s = card u s + if s x then 1 else 0 := by
  by_cases h : s x <;> simp [card,h]

theorem card_congr {u : List Nat} {s t : Nat → Prop} (h : ∀ x ∈ u, s x ↔ t x) :
    card u s = card u t := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [card_cons,card_cons,ih (fun v hv => h v (.tail _ hv)), propext (h x (.head _))]

theorem card_mono {u : List Nat} {s t : Nat → Prop} (h : ∀ x ∈ u, s x → t x) :
    card u s ≤ card u t := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons x u ih =>
    have := ih (fun v hv => h v (.tail _ hv))
    have := h x (.head _)
    rw [card_cons,card_cons]
    by_cases hs : s x <;> by_cases ht : t x <;> simp_all <;> omega

theorem card_zero {u : List Nat} {s : Nat → Prop} :
    card u s = 0 ↔ ∀ x ∈ u, ¬s x := by
  induction u with
  | nil => simp [card]
  | cons x u ih => rw [card_cons]; by_cases h : s x <;> simp [h,ih]

theorem card_single {u : List Nat} (hd : u.Nodup) {x : Nat} :
    card u (· = x) = if x ∈ u then 1 else 0 := by
  induction u with
  | nil => simp [card]
  | cons v u ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    rw [card_cons,ih ht]
    by_cases h : v = x <;> by_cases ht : x ∈ u <;> simp_all <;> grind

theorem card_difference (u : List Nat) (s t : Nat → Prop) :
    card u (fun x => s x ∧ t x) + card u (fun x => s x ∧ ¬ t x) = card u s := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [card_cons,card_cons,card_cons]; by_cases hs : s x <;> by_cases ht : t x <;> simp [hs,ht] <;> omega

theorem card_union (u : List Nat) (s t : Nat → Prop) :
    card u (fun x => s x ∨ t x) = card u s + card u (fun x => t x ∧ ¬s x) := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [card_cons,card_cons,card_cons]; by_cases hs : s x <;> by_cases ht : t x <;> simp [hs,ht] <;> omega

def neighbors (vs : List Nat) (R : Nat → Nat → Prop) (s : Nat → Prop) (c : Nat) :=
  ∃ x ∈ vs, s x ∧ R x c

def HallCondition (vs cs : List Nat) (R : Nat → Nat → Prop) (s p : Nat → Prop) :=
  ∀ t : Nat → Prop, (∀ x, t x → s x) →
    card vs t ≤ card cs (fun c => p c ∧ neighbors vs R t c)

def Representatives (vs cs : List Nat) (R : Nat → Nat → Prop) (s p : Nat → Prop) :=
  ∃ f : Nat → Nat, (∀ x ∈ vs, s x → f x ∈ cs ∧ p (f x) ∧ R x (f x)) ∧
    ∀ x ∈ vs, ∀ y ∈ vs, s x → s y → f x = f y → x = y

private theorem combine {vs cs : List Nat} {R : Nat → Nat → Prop} {s b p q : Nat → Prop}
    (_hb : ∀ x, b x → s x)
    (left : Representatives vs cs R b (fun c => p c ∧ q c))
    (right : Representatives vs cs R (fun x => s x ∧ ¬b x) (fun c => p c ∧ ¬q c)) :
    Representatives vs cs R s p := by
  obtain ⟨f,hf,fi⟩ := left
  obtain ⟨g,hg,gi⟩ := right
  refine ⟨fun x => if b x then f x else g x, ?_, ?_⟩
  · intro x hx sx
    by_cases bx : b x
    · obtain ⟨mem,⟨hc,_⟩,hr⟩ := hf x hx bx
      simpa [bx] using And.intro mem (And.intro hc hr)
    · obtain ⟨mem,⟨hc,_⟩,hr⟩ := hg x hx ⟨sx,bx⟩
      simpa [bx] using And.intro mem (And.intro hc hr)
  · intro x hx y hy sx sy he
    by_cases bx : b x <;> by_cases by' : b y <;> simp [bx,by'] at he
    · exact fi x hx y hy bx by' he
    · have hq := (hf x hx bx).2.1.2
      exact False.elim ((hg y hy ⟨sy,by'⟩).2.1.2 (he ▸ hq))
    · have hq := (hf y hy by').2.1.2
      exact False.elim ((hg x hx ⟨sx,bx⟩).2.1.2 (he.symm ▸ hq))
    · exact gi x hx y hy ⟨sx,bx⟩ ⟨sy,by'⟩ he

theorem marriage (vs cs : List Nat) (vd : vs.Nodup) (cd : cs.Nodup)
    (R : Nat → Nat → Prop) (s p : Nat → Prop)
    (hall : HallCondition vs cs R s p) : Representatives vs cs R s p := by
  classical
  by_cases empty : card vs s = 0
  · exact ⟨fun _ => 0, fun x hx sx => False.elim (card_zero.mp empty x hx sx),
      fun x hx _ _ sx => False.elim (card_zero.mp empty x hx sx)⟩
  let N := neighbors vs R
  by_cases tight : ∃ b : Nat → Prop, (∀ x, b x → s x) ∧ 0 < card vs b ∧
      card vs b < card vs s ∧ card cs (fun c => p c ∧ N b c) = card vs b
  · obtain ⟨b,hb,hpos,hlt,eq⟩ := tight
    let rest := fun x => s x ∧ ¬b x
    have parts : card vs b + card vs rest = card vs s := by
      have hh := card_difference vs s b
      rw [card_congr (s := fun x => s x ∧ b x) (t := b) (fun x _ => ⟨And.right,fun bx => ⟨hb x bx,bx⟩⟩)] at hh
      exact hh
    have leftHall : HallCondition vs cs R b (fun c => p c ∧ N b c) := by
      intro t ht
      have hh := hall t (fun x tx => hb x (ht x tx))
      apply Nat.le_trans hh
      apply card_mono
      rintro c _ ⟨pc,hn⟩
      obtain ⟨x,hx,tx,rc⟩ := hn
      exact ⟨⟨pc,x,hx,ht x tx,rc⟩,x,hx,tx,rc⟩
    have rightHall : HallCondition vs cs R rest (fun c => p c ∧ ¬N b c) := by
      intro t ht
      let U := fun x => b x ∨ t x
      have hh := hall U (fun x hx => hx.elim (hb x) (fun tx => (ht x tx).1))
      have vertices : card vs U = card vs b + card vs t := by
        rw [show card vs U = _ from card_union vs b t]
        rw [card_congr (t := t) (fun x _ => ⟨And.left,fun tx => ⟨tx,(ht x tx).2⟩⟩)]
      have colors : card cs (fun c => p c ∧ neighbors vs R U c) =
          card cs (fun c => p c ∧ N b c) + card cs (fun c => (p c ∧ ¬N b c) ∧ neighbors vs R t c) := by
        let A := fun c => p c ∧ N b c
        let B := fun c => p c ∧ N t c
        calc
          _ = card cs (fun c => A c ∨ B c) := by
            apply card_congr
            intro c _
            dsimp [A,B,N,neighbors,U]
            grind
          _ = _ := by
            rw [card_union]
            congr 1
            apply card_congr
            intro c _
            dsimp [A,B,N]
            grind
      rw [vertices,colors,eq] at hh
      exact Nat.le_of_add_le_add_left hh
    have restSmaller : card vs rest < card vs s := by omega
    exact combine hb (marriage vs cs vd cd R b _ leftHall)
      (marriage vs cs vd cd R rest _ rightHall)
  · obtain ⟨v,hv,sv⟩ : ∃ v ∈ vs, s v := by
      apply Classical.byContradiction
      intro hn
      exact empty (card_zero.mpr (fun x hx sx => hn ⟨x,hx,sx⟩))
    let one := fun x => x = v
    have singleton : card vs one = 1 := by simp [one,card_single vd,hv]
    have hnb := hall one (fun x hx => hx ▸ sv)
    obtain ⟨c,hc,pc,rc⟩ : ∃ c ∈ cs, p c ∧ R v c := by
      apply Classical.byContradiction
      intro hn
      have hzero : card cs (fun c => p c ∧ neighbors vs R one c) = 0 := by
        apply card_zero.mpr
        rintro c hc ⟨pc,x,_,eq,rc⟩
        exact hn ⟨c,hc,pc,(show x = v from eq) ▸ rc⟩
      omega
    let rest := fun x => s x ∧ x ≠ v
    have size : card vs rest + 1 = card vs s := by
      have hh := card_difference vs s one
      rw [card_congr (s := fun x => s x ∧ one x) (t := one)
        (fun x _ => ⟨And.right,fun h => ⟨h ▸ sv,h⟩⟩),singleton] at hh
      exact (Nat.add_comm ..).trans hh
    have rightHall : HallCondition vs cs R rest (fun y => p y ∧ y ≠ c) := by
      intro t ht
      by_cases hz : card vs t = 0
      · omega
      have small : card vs t < card vs s := by
        have := card_mono (u := vs) (fun x _ tx => ht x tx)
        omega
      let A := fun y => p y ∧ N t y
      have orig := hall t (fun x tx => (ht x tx).1)
      have strict : card vs t < card cs A := by
        apply Nat.lt_of_le_of_ne orig
        intro he
        exact tight ⟨t,fun x tx => (ht x tx).1,by omega,small,he.symm⟩
      have hh := card_difference cs A (· = c)
      have single := card_mono (u := cs) (s := fun y => A y ∧ y = c) (t := (· = c)) (fun _ _ h => h.2)
      simp only [card_single cd, hc, ite_true] at single
      have same : card cs (fun y => A y ∧ y ≠ c) =
          card cs (fun y => (p y ∧ y ≠ c) ∧ neighbors vs R t y) := by
        apply card_congr
        intro y _
        dsimp [A,N]
        grind
      change card vs t ≤ card cs (fun y => (p y ∧ y ≠ c) ∧ neighbors vs R t y)
      rw [← same, ← Nat.lt_succ_iff]
      rw [← hh] at strict
      exact Nat.lt_of_lt_of_le strict (by simpa only [Nat.one_add] using Nat.add_le_add_right single _)
    have restSmaller : card vs rest < card vs s := by omega
    have left : Representatives vs cs R one (fun y => p y ∧ y = c) := by
      refine ⟨fun _ => c, ?_, ?_⟩
      · intro x _ h
        exact ⟨hc,⟨pc,rfl⟩,(show x = v from h).symm ▸ rc⟩
      · intro x _ y _ hx hy _
        exact (show x = v from hx).trans (show y = v from hy).symm
    exact combine (b := one) (q := fun y => y = c) (fun x h => (show x = v from h) ▸ sv) left (marriage vs cs vd cd R rest _ rightHall)
termination_by card vs s
decreasing_by all_goals assumption
end
end Reed.Hall
