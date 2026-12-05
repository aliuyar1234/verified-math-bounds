import Std

namespace HypergraphTransversal.Packing

def Independent (adj : α → α → Bool) (S : List α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adj a b = false

def Clique (adj : α → α → Bool) (S : List α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adj a b = true

private theorem bounded_max (P : Nat → Prop) (hz : P 0) (n : Nat) :
    ∃ a, P a ∧ ∀ b ≤ n, P b → b ≤ a := by
  induction n with
  | zero => exact ⟨0,hz,fun _ hb _ => hb⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,fun _ hb _ => hb⟩
    · obtain ⟨a,ha,hm⟩ := ih
      refine ⟨a,ha,?_⟩
      intro b hb hp
      apply hm b _ hp
      by_cases he : b = n+1
      · exact False.elim (h (he ▸ hp))
      · omega

private theorem independent_cons {adj : α → α → Bool} (hsymm : ∀ a b, adj a b = adj b a)
    {S : List α} {y : α} (hi : Independent adj S) (hy : ∀ a ∈ S, adj y a = false) :
    Independent adj (y :: S) := by
  intro a ha b hb hab
  rcases List.mem_cons.mp ha with h | ha'
  · subst a
    rcases List.mem_cons.mp hb with h | hb'
    · exact False.elim (hab h.symm)
    · exact hy b hb'
  · rcases List.mem_cons.mp hb with h | hb'
    · subst b
      rw [hsymm]
      exact hy a ha'
    · exact hi a ha' b hb' hab

theorem packing_structure [DecidableEq α] (X : List α) (_hX : X.Nodup) (hne : X ≠ [])
    (adj : α → α → Bool) (hsymm : ∀ a b, adj a b = adj b a) :
    ∃ S : List α, S.Nodup ∧ S ⊆ X ∧ S ≠ [] ∧ Independent adj S ∧
      (∀ y ∈ X, y ∉ S → 0 < (S.filter (adj y)).length) ∧
      (∀ x ∈ S, Clique adj (x :: ((X.filter (fun y => y ∉ S)).filter
        (fun y => decide (S.filter (adj y) = [x]))))) := by
  let feasible (j : Nat) := ∃ T : List α, T.Nodup ∧ T ⊆ X ∧ Independent adj T ∧ T.length = j
  have empty : feasible 0 := ⟨[],by simp,by simp,by simp [Independent],rfl⟩
  obtain ⟨j,⟨S,hS,hsub,hi,rfl⟩,maximal⟩ := bounded_max feasible empty X.length
  have maxS (T : List α) (hT : T.Nodup) (hTsub : T ⊆ X) (hTi : Independent adj T) :
      T.length ≤ S.length :=
    maximal _ (hT.length_le_of_subset hTsub) ⟨T,hT,hTsub,hTi,rfl⟩
  have nonempty : S ≠ [] := by
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil X hne
    have := maxS [x] (by simp) (by simpa using hx) (by simp [Independent])
    intro he
    simp [he] at this
  refine ⟨S,hS,hsub,nonempty,hi,?_,?_⟩
  · intro y hy hyn
    by_cases hy0 : (S.filter (adj y)).length = 0
    · have hnil := List.length_eq_zero_iff.mp hy0
      have hyadj (a : α) (ha : a ∈ S) : adj y a = false := by
        cases hh : adj y a with
        | false => rfl
        | true =>
          have hm := List.mem_filter.mpr ⟨ha,hh⟩
          rw [hnil] at hm
          contradiction
      have := maxS (y :: S) (List.nodup_cons.mpr ⟨hyn,hS⟩)
        (by simpa using And.intro hy hsub) (independent_cons hsymm hi hyadj)
      simp only [List.length_cons] at this
      omega
    · omega
  · intro x hx
    let privateTo := (X.filter (fun y => y ∉ S)).filter (fun y => decide (S.filter (adj y) = [x]))
    have spec (a : α) (ha : a ∈ privateTo) :
        a ∈ X ∧ a ∉ S ∧ S.filter (adj a) = [x] := by
      simpa [privateTo, and_assoc,and_left_comm,and_comm] using ha
    have adjacent (a : α) (ha : a ∈ privateTo) : adj a x = true := by
      have hs := (spec a ha).2.2
      have hm : x ∈ S.filter (adj a) := by simp [hs]
      exact (List.mem_filter.mp hm).2
    have outside (a : α) (ha : a ∈ privateTo) (b : α) (hb : b ∈ S.erase x) :
        adj a b = false := by
      have ⟨hne',hbs⟩ := hS.mem_erase_iff.mp hb
      cases hab : adj a b with
      | false => rfl
      | true =>
        have hm : b ∈ S.filter (adj a) := List.mem_filter.mpr ⟨hbs,hab⟩
        rw [(spec a ha).2.2] at hm
        exact False.elim (hne' (List.mem_singleton.mp hm))
    have pair (a : α) (ha : a ∈ privateTo) (b : α) (hb : b ∈ privateTo) (hab : a ≠ b) :
        adj a b = true := by
      cases he : adj a b with
      | true => rfl
      | false =>
        let R := S.erase x
        have hR : R ⊆ S := List.erase_subset
        have hR' : R.Nodup := List.Nodup.erase _ hS
        have hiR : Independent adj R := fun u hu v hv => hi u (hR hu) v (hR hv)
        obtain ⟨haX,haS,_⟩ := spec a ha
        obtain ⟨hbX,hbS,_⟩ := spec b hb
        have hbr : b ∉ R := fun hm => hbS (hR hm)
        have har : a ∉ R := fun hm => haS (hR hm)
        have nd : (a :: b :: R).Nodup := by simp [hab,har,hbr,hR']
        have sub : a :: b :: R ⊆ X := by simp [haX,hbX,List.Subset.trans hR hsub]
        have indB : Independent adj (b :: R) := independent_cons hsymm hiR (outside _ hb)
        have ind : Independent adj (a :: b :: R) := independent_cons hsymm indB (by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hh
          · exact he
          · exact outside a ha c hh)
        have hm := maxS _ nd sub ind
        simp [R,List.length_erase_of_mem hx] at hm
        omega
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · exact False.elim (hab rfl)
    · rw [hsymm]
      exact adjacent b hb
    · exact adjacent a ha
    · exact pair a ha b hb hab

end HypergraphTransversal.Packing
