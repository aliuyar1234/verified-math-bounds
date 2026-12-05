import ShortestCycleCover.TiltCover

namespace ShortestCycleCover.Cubic

/-- Count a union by counting witnesses. A pentagon can be counted more
    than once when two different bad edges spoil it. -/
theorem witness_count [DecidableEq α] (items : List α) (nd : items.Nodup) (bins : List (List α))
    (covered : ∀ p ∈ items, ∃ bucket ∈ bins, p ∈ bucket) :
    items.length ≤ nsum bins List.length := by
  have membership (xs : List α) (x : α) (h : x ∈ xs) :
      1 ≤ nsum xs (fun a => (decide (a=x)).toNat) := by
    have := nsum_member h (fun a => (decide (a=x)).toNat); simpa using this
  have low := nsum_mono (xs:=items) (f:=fun _ => 1)
    (g:=fun p => nsum bins (fun bin => nsum bin (fun q => (decide (q=p)).toNat))) (by
      intro p hp; obtain ⟨bin,mem,hit⟩ := covered p hp
      exact Nat.le_trans (membership bin p hit) (nsum_member mem (fun bin => nsum bin (fun q => (decide (q=p)).toNat))))
  rw [nsum_const,Nat.one_mul,nsum_swap] at low
  apply Nat.le_trans low
  apply nsum_mono; intro bin _
  rw [nsum_swap]
  have atMost (q : α) : nsum items (fun p => (decide (q=p)).toNat) ≤ 1 := by
    have eq (p : α) : (decide (q=p)).toNat = if q=p then 1 else 0 := by by_cases h : q=p <;> simp [h]
    simp only [eq,nsum_pick items nd q]
    split <;> omega
  have h := nsum_mono (xs:=bin) (g:=fun _ => 1) (fun q _ => atMost q)
  simpa [nsum_const] using h

/-- A clean pentagon uses five distinct outer vertices. At most three
    pentagons can use any single outer vertex in a cubic graph. -/
theorem incidence_centers {P V : Type} [DecidableEq V] [DecidableEq P]
    (clean : List P) (nd : clean.Nodup) (ports : P → List V)
    (five : ∀ p ∈ clean, (ports p).length=5)
    (three : ∀ v, (clean.filter (fun p => decide (v ∈ ports p))).length ≤ 3) :
    ∃ ys : List P, ys.Sublist clean ∧
      ys.Pairwise (fun a b => ∀ v ∈ ports a, v ∉ ports b) ∧ clean.length ≤ 11*ys.length := by
  let conflict := fun a b => decide (a≠b) && (ports a).any (fun v => decide (v ∈ ports b))
  have small (a : P) (ha : a ∈ clean) : (clean.filter (conflict a)).length ≤ 10 := by
    let bucket := fun v => clean.filter (fun b => decide (a≠b ∧ v ∈ ports b))
    have cap (v : V) (hv : v ∈ ports a) : (bucket v).length ≤ 2 := by
      have total := three v
      have eq : (clean.filter (fun p => decide (v ∈ ports p))).length =
          (bucket v).length+1 := by
        simp only [← nsum_bool]
        have split (p : P) : (decide (v ∈ ports p)).toNat =
            (decide (a≠p ∧ v ∈ ports p)).toNat+(if a=p then 1 else 0) := by
          by_cases h : a=p
          · subst p; simp [hv]
          · simp [h]
        unfold bucket
        simp only [← nsum_bool,split,nsum_add,nsum_pick clean nd a,ha,↓reduceIte]
      omega
    let bins := (ports a).map bucket
    have union := witness_count (clean.filter (conflict a)) (List.filter_sublist.nodup nd) bins (by
      intro b hb
      obtain ⟨mem,hit⟩ := List.mem_filter.mp hb
      obtain ⟨ne,share⟩ := (Bool.and_eq_true _ _).mp hit
      obtain ⟨v,hv,uses⟩ := List.any_eq_true.mp share
      exact ⟨bucket v,List.mem_map.mpr ⟨v,hv,rfl⟩,List.mem_filter.mpr ⟨mem,by simp_all⟩⟩)
    have h := nsum_mono (xs:=ports a) (g:=fun _ => 2) cap
    rw [nsum_const,five a ha] at h
    have eq : nsum bins List.length=nsum (ports a) (fun v => (bucket v).length) := by
      simp [nsum,bins,List.map_map,Function.comp_def]
    omega
  obtain ⟨ys,sub,indep,size⟩ := greedy conflict 10 clean small
  have unique := sub.nodup nd
  have combine (ls : List P) (u : ls.Nodup) (h : ls.Pairwise (fun a b => conflict a b=false)) :
      ls.Pairwise (fun a b => a≠b ∧ conflict a b=false) := by
    induction ls with
    | nil => exact .nil
    | cons a xs ih =>
      have ⟨fresh,tail⟩ := List.nodup_cons.mp u
      have ⟨head,rest⟩ := List.pairwise_cons.mp h
      exact List.pairwise_cons.mpr ⟨fun b hb => ⟨fun eq => fresh (eq ▸ hb),head b hb⟩,ih tail rest⟩
  have both := combine ys unique indep
  refine ⟨ys,sub,?_,size⟩
  apply List.Pairwise.imp _ both
  intro a b pair v hv he
  have share : (ports a).any (fun u => decide (u ∈ ports b))=true :=
    List.any_eq_true.mpr ⟨v,hv,decide_eq_true he⟩
  have bad : conflict a b=true := by simp [conflict,pair.1,share]
  exact Bool.noConfusion (bad.symm.trans pair.2)

end ShortestCycleCover.Cubic
