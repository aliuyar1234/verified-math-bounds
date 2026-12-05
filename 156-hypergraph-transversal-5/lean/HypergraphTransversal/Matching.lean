import HypergraphTransversal.MatchingLocal
import HypergraphTransversal.MatchingCharge

namespace HypergraphTransversal.Matching

variable {α : Type u}

private theorem fst_mem {p : α × α} {M : List (α × α)} (h : p ∈ M) : p.1 ∈ ends M :=
  List.mem_flatMap.mpr ⟨p,h,by simp⟩

private theorem matching_nodup (M : List (α × α)) (hm : (ends M).Nodup) : M.Nodup := by
  induction M with
  | nil => simp
  | cons p M ih =>
    change (p.1 :: p.2 :: ends M).Nodup at hm
    simp only [List.nodup_cons] at hm
    apply List.nodup_cons.mpr
    exact ⟨fun h => hm.1 (List.mem_cons_of_mem _ (fst_mem h)), ih hm.2.2⟩

private theorem last_satisfying (P : Nat → Prop) (h0 : P 0) (b : Nat) :
    ∃ t, P t ∧ t ≤ b ∧ ∀ s, P s → s ≤ b → s ≤ t := by
  induction b with
  | zero => exact ⟨0,h0,by omega,by omega⟩
  | succ b ih =>
    by_cases h : P (b+1)
    · exact ⟨b+1,h,by omega,by omega⟩
    · obtain ⟨t,ht,hb,hm⟩ := ih
      refine ⟨t,ht,by omega,?_⟩
      intro s hs hs'
      exact hm s hs (by by_cases eq : s = b+1
                        · exact False.elim (h (eq ▸ hs))
                        · omega)

theorem maximum_exists (E : List (α × α)) : ∃ M, IsMaximum E M := by
  let P := fun t => ∃ M, MatchingIn E M ∧ M.length = t
  have hnil : P 0 := ⟨[], ⟨by simp, by simp [ends]⟩, rfl⟩
  obtain ⟨t,⟨M,hm,rfl⟩,_,ht⟩ := last_satisfying P hnil E.length
  refine ⟨M,hm,fun N hn => ht _ ⟨N,hn,rfl⟩ ?_⟩
  exact (matching_nodup N hn.2).length_le_of_subset hn.1

variable [DecidableEq α]

private def outside (p : α × α) (e : α × α) := !(touch p.1 e || touch p.2 e)

private theorem pair_iff {p e : α × α} : samePair p e = true ↔
    (p.1 = e.1 ∧ p.2 = e.2) ∨ (p.1 = e.2 ∧ p.2 = e.1) := by
  simp [samePair, Prod.ext_iff]

private theorem both_touch {p e : α × α} (hp : p.1 ≠ p.2) :
    (touch p.1 e && touch p.2 e) = samePair p e := by
  apply Bool.eq_iff_iff.mpr
  rw [pair_iff]
  simp only [touch, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  grind

private theorem endpoint_account (p : α × α) (hp : p.1 ≠ p.2) (E : List (α × α)) :
    (E.filter (outside p)).length + E.countP (touch p.1) + E.countP (touch p.2) =
      E.length + E.countP (samePair p) := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.filter_cons, List.countP_cons, List.length_cons]
    rw [← both_touch (e := e) hp]
    cases h₁ : touch p.1 e <;> cases h₂ : touch p.2 e <;> simp [outside,h₁,h₂] <;> omega

private theorem pick_heavy {E : List (α × α)} (h : ¬ ∀ p : α × α, E.countP (samePair p) ≤ 2) :
    ∃ p ∈ E, 3 ≤ E.countP (samePair p) := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro p
  by_cases hb : E.countP (samePair p) ≤ 2
  · exact hb
  · have hh : 0 < E.countP (samePair p) := by omega
    obtain ⟨e,he,hpe⟩ := List.countP_pos_iff.mp hh
    have hc : E.countP (samePair p) = E.countP (samePair e) := by
      apply List.countP_congr
      intro f _
      simp only [pair_iff] at hpe ⊢
      grind
    exact False.elim (hn ⟨e,he,by omega⟩)

private theorem heavy_step {E : List (α × α)} {p : α × α} (hp : p ∈ E)
    (hl : ∀ e ∈ E, e.1 ≠ e.2) (hd : ∀ v, E.countP (touch v) ≤ 5)
    (heavy : 3 ≤ E.countP (samePair p)) :
    let R := E.filter (outside p)
    R.length < E.length ∧ E.length ≤ R.length+7 ∧
    ∀ M, MatchingIn R M → MatchingIn E (p :: M) := by
  intro R
  have count := endpoint_account p (hl p hp) E
  have hd₁ := hd p.1
  have hd₂ := hd p.2
  have hstrict : R.length < E.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨p,hp,by simp [outside,touch]⟩
  refine ⟨hstrict,by dsimp [R] at *; omega,?_⟩
  intro M hm
  have hclear : ∀ v ∈ ends M, v ≠ p.1 ∧ v ≠ p.2 := by
    intro v hv
    obtain ⟨e,he,hev⟩ := List.mem_flatMap.mp hv
    have hout := (List.mem_filter.mp (hm.1 he)).2
    simp only [outside, touch, Bool.not_eq_true', Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at hout
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hev
    grind
  refine ⟨?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with he | he
    · exact he ▸ hp
    · exact (List.mem_filter.mp (hm.1 he)).1
  · change (p.1 :: p.2 :: ends M).Nodup
    simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨hl p hp,fun h => (hclear _ h).1 rfl⟩,fun h => (hclear _ h).2 rfl,hm.2⟩

/-- Remove a heavy pair first. Its two endpoints account for at most seven edges. -/
private theorem extend_from_two_copies
    (light : ∀ (F : List (α × α)), (∀ e ∈ F, e.1 ≠ e.2) →
      (∀ v, F.countP (touch v) ≤ 5) → (∀ p, F.countP (samePair p) ≤ 2) →
      ∃ M, MatchingIn F M ∧ F.length ≤ 7 * M.length)
    (E : List (α × α)) (hl : ∀ e ∈ E, e.1 ≠ e.2) (hd : ∀ v, E.countP (touch v) ≤ 5) :
    ∃ M, MatchingIn E M ∧ E.length ≤ 7 * M.length := by
  induction hlen : E.length using Nat.strongRecOn generalizing E with
  | ind len ih =>
    by_cases h : ∀ p : α × α, E.countP (samePair p) ≤ 2
    · simpa only [← hlen] using light E hl hd h
    · obtain ⟨p,hp,hheavy⟩ := pick_heavy h
      let R := E.filter (outside p)
      obtain ⟨hlt,hcost,hins⟩ := heavy_step hp hl hd hheavy
      have ihR := ih R.length (by simpa only [← hlen] using hlt) R
      have hRloop : ∀ e ∈ R, e.1 ≠ e.2 := fun e he => hl e (List.mem_filter.mp he).1
      have hRdeg : ∀ v, R.countP (touch v) ≤ 5 :=
        fun v => Nat.le_trans List.filter_sublist.countP_le (hd v)
      obtain ⟨M,hm,hsize⟩ := ihR hRloop hRdeg rfl
      refine ⟨p :: M,hins M hm,?_⟩
      change R.length + _ ≥ E.length at hcost
      simp only [List.length_cons]
      omega

/-- A loopless indexed multigraph of maximum degree five has a matching
    whose cardinality is at least one seventh of its number of edges. -/
theorem exists_matching (E : List (α × α)) (hl : ∀ e ∈ E, e.1 ≠ e.2)
    (hd : ∀ v, E.countP (touch v) ≤ 5) :
    ∃ M, M ⊆ E ∧ (ends M).Nodup ∧ E.length ≤ 7 * M.length := by
  obtain ⟨M,⟨hs,hn⟩,hb⟩ := extend_from_two_copies (α := α) (fun F hlo hdeg htwo => by
    obtain ⟨N,hn⟩ := maximum_exists F
    exact ⟨N,hn.1,charge_bound F N hlo hn.1
      (fun e he => maximum_covers_edge hn he (hlo e he))
      hdeg (fun _ hp => local_bound hn hdeg htwo hp)⟩) E hl hd
  exact ⟨M,hs,hn,hb⟩

theorem maximum_bound {E M : List (α × α)} (hm : IsMaximum E M)
    (hl : ∀ e ∈ E, e.1 ≠ e.2) (hd : ∀ v, E.countP (touch v) ≤ 5) :
    E.length ≤ 7 * M.length := by
  obtain ⟨N,hs,hn,hN⟩ := exists_matching E hl hd
  exact Nat.le_trans hN (Nat.mul_le_mul_left 7 (hm.2 N ⟨hs,hn⟩))

end HypergraphTransversal.Matching
