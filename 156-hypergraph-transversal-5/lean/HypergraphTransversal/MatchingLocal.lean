import HypergraphTransversal.MatchingExchange

namespace HypergraphTransversal.Matching
variable {α : Type u} [DecidableEq α]

private theorem count_or_le {β : Type _} (E : List β) (f g : β → Bool) :
    E.countP (fun e => f e || g e) ≤ E.countP f + E.countP g := by
  induction E with
  | nil => simp
  | cons a t ih => cases ha : f a <;> cases hb : g a <;> simp [ha,hb] <;> omega

private theorem count_strict {β : Type _} {E : List β} {f g : β → Bool} {p : β}
    (hp : p ∈ E) (hf : f p = false) (hg : g p = true)
    (h : ∀ e ∈ E, f e → g e) : E.countP f < E.countP g := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hp
  have hl : l.countP f ≤ l.countP g :=
    List.countP_mono_left fun e he => h e (by simp [he])
  have hr : r.countP f ≤ r.countP g :=
    List.countP_mono_left fun e he => h e (by simp [he])
  simp only [List.countP_append,List.countP_cons,hf,hg,ite_false,ite_true,Bool.false_eq_true]
  omega

private def Mate (a : α) (e : α × α) (b : α) : Prop :=
  (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)

private theorem outside_mate {M : List (α × α)} {a : α} {e : α × α}
    (ha : a ∈ ends M) (he : external M e) (ht : touch a e) :
    ∃ b, Mate a e b ∧ b ∉ ends M := by
  have h : e.1 ∉ ends M ∨ e.2 ∉ ends M := by simpa [external] using he
  have h' : a = e.1 ∨ a = e.2 := by simpa [touch] using ht
  rcases h' with rfl | rfl
  · exact ⟨e.2,Or.inl ⟨rfl,rfl⟩,h.resolve_left (fun hn => hn ha)⟩
  · exact ⟨e.1,Or.inr ⟨rfl,rfl⟩,h.resolve_right (fun hn => hn ha)⟩

private theorem same_of_mate {a b : α} {e : α × α} (h : Mate a e b) :
    samePair (a,b) e := by
  rcases e with ⟨u,v⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [samePair]

theorem local_bound {E M : List (α × α)} (hm : IsMaximum E M)
    (hd : ∀ v, E.countP (touch v) ≤ 5)
    (h2 : ∀ p : α × α, E.countP (samePair p) ≤ 2) {p : α × α} (hp : p ∈ M)
    :
    E.countP (fun e => external M e && (touch p.1 e || touch p.2 e)) ≤ 4 := by
  let f := fun (e : α × α) => external M e && touch p.1 e
  let g := fun (e : α × α) => external M e && touch p.2 e
  have hsum : E.countP (fun e => external M e && (touch p.1 e || touch p.2 e)) ≤
      E.countP f + E.countP g := by
    refine Nat.le_trans (List.countP_mono_left (q := fun e => f e || g e) ?_)
      (count_or_le E f g)
    intro e _ h
    simpa [f,g,Bool.and_or_distrib_left] using h
  have hp₁ : p.1 ∈ ends M := List.mem_flatMap.mpr ⟨p,hp,by simp⟩
  have hp₂ : p.2 ∈ ends M := List.mem_flatMap.mpr ⟨p,hp,by simp⟩
  have hint : external M p = false := by simp [external,hp₁,hp₂]
  have hsingle (a : α) (ha : touch a p) :
      E.countP (fun e => external M e && touch a e) ≤ 4 := by
    have hc := count_strict (p := p) (f := fun e => external M e && touch a e)
      (hm.1.1 hp) (by simp [hint]) ha (fun _ _ h => (Bool.and_eq_true_iff.mp h).2)
    have := hd a
    omega
  by_cases hf : 0 < E.countP f
  · by_cases hg : 0 < E.countP g
    · obtain ⟨e,he,hef⟩ := List.countP_pos_iff.mp hf
      obtain ⟨s,hs,hsg⟩ := List.countP_pos_iff.mp hg
      obtain ⟨x,hx,hxo⟩ := outside_mate hp₁ (Bool.and_eq_true_iff.mp hef).1
        (Bool.and_eq_true_iff.mp hef).2
      obtain ⟨y,hy,hyo⟩ := outside_mate hp₂ (Bool.and_eq_true_iff.mp hsg).1
        (Bool.and_eq_true_iff.mp hsg).2
      have hxy := maximum_cross_eq hm hp he hs hx hy hxo hyo
      subst y
      have hf2 : E.countP f ≤ E.countP (samePair (p.1,x)) := by
        apply List.countP_mono_left
        intro a ha hf'
        obtain ⟨z,hz,hzo⟩ := outside_mate hp₁ (Bool.and_eq_true_iff.mp hf').1
          (Bool.and_eq_true_iff.mp hf').2
        have hzx := maximum_cross_eq hm hp ha hs hz hy hzo hyo
        exact same_of_mate (hzx ▸ hz)
      have hg2 : E.countP g ≤ E.countP (samePair (p.2,x)) := by
        apply List.countP_mono_left
        intro a ha hg'
        obtain ⟨z,hz,hzo⟩ := outside_mate hp₂ (Bool.and_eq_true_iff.mp hg').1
          (Bool.and_eq_true_iff.mp hg').2
        have hxz := maximum_cross_eq hm hp he ha hx hz hxo hzo
        exact same_of_mate (hxz.symm ▸ hz)
      have := h2 (p.1,x)
      have := h2 (p.2,x)
      omega
    · have h := hsingle p.1 (by simp [touch])
      change E.countP f ≤ 4 at h
      omega
  · have h := hsingle p.2 (by simp [touch])
    change E.countP g ≤ 4 at h
    omega

end HypergraphTransversal.Matching
