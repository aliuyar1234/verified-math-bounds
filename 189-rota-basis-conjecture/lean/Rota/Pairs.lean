module

public import Rota.Pivot

@[expose] public section
open Set Matroid
namespace Rota.Split
variable {α : Type*} {M : Matroid α}

noncomputable def key (M : Matroid α) (x : α) := M.closure {x}

theorem pair_base (hr : M.eRank = 2) {x y : α}
    (hx : M.IsNonloop x) (hy : M.IsNonloop y) (hne : key M x ≠ key M y) :
    M.IsBase {x,y} := by
  have h := mt (hx.closure_eq_closure_iff_eq_or_dep hy).mpr hne
  have hi : M.Indep {x,y} := Classical.byContradiction (fun h' => h (.inr h'))
  have hxy : x ∉ ({y} : Set α) := fun h' => h (.inl h')
  apply hi.isBase_of_eRk_ge (Set.toFinite _)
  rw [hr,hi.eRk_eq_encard,encard_insert_of_notMem hxy,encard_singleton]
  exact le_rfl

theorem pair_enum (hr : M.eRank = 2) {A : Set α} (ha : M.IsBase A) :
    ∃ a b, A = {a,b} ∧ key M a ≠ key M b := by
  obtain ⟨f,hi,rfl⟩ := enumerate_base (n := 2) hr ha
  have eq : range f = {f 0,f 1} := by
    ext x; constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp
    · rintro (rfl|h)
      · exact ⟨0,rfl⟩
      · exact ⟨1, (mem_singleton_iff.mp h).symm⟩
  have h0 := ha.indep.isNonloop_of_mem (mem_range_self 0)
  have h1 := ha.indep.isNonloop_of_mem (mem_range_self 1)
  refine ⟨_,_,eq,?_⟩
  rw [ne_eq,key,key,h0.closure_eq_closure_iff_eq_or_dep h1]
  rw [eq] at ha
  exact fun h => h.elim (fun h' => (by decide : (0 : Fin 2) ≠ 1) (hi h'))
    (fun h' => h' ha.indep)

theorem two_pairs (hr : M.eRank = 2) {D E : Set α} (hd : M.IsBase D) (he : M.IsBase E) :
    ∃ a b c d, D = {a,b} ∧ E = {c,d} ∧ M.IsBase {a,c} ∧ M.IsBase {b,d} := by
  obtain ⟨a,b,rfl,hab⟩ := pair_enum hr hd
  obtain ⟨c,d,rfl,hcd⟩ := pair_enum hr he
  have pa := hd.indep.isNonloop_of_mem (mem_insert a {b})
  have pb := hd.indep.isNonloop_of_mem (show b ∈ ({a,b} : Set α) by simp)
  have pc := he.indep.isNonloop_of_mem (mem_insert c {d})
  have pd := he.indep.isNonloop_of_mem (show d ∈ ({c,d} : Set α) by simp)
  by_cases h : key M a ≠ key M c ∧ key M b ≠ key M d
  · exact ⟨a,b,c,d,rfl,rfl,pair_base hr pa pc h.1,pair_base hr pb pd h.2⟩
  exact ⟨a,b,d,c,rfl,pair_comm _ _,pair_base hr pa pd (by grind),pair_base hr pb pc (by grind)⟩

private theorem orient {β : Type*} (k : α → β) (a b c d e f : α)
    (h1 : k a ≠ k b) (h2 : k c ≠ k d) (h3 : k e ≠ k f) :
    ∃ x y u v s t, ({a,b} : Set α) = {x,y} ∧ ({c,d} : Set α) = {u,v} ∧
      ({e,f} : Set α) = {s,t} ∧ k x ≠ k t ∧ k y ≠ k u ∧ k v ≠ k s := by
  let ok (p q r s t u : α) := k p ≠ k u ∧ k q ≠ k r ∧ k s ≠ k t
  have h : ok a b c d e f ∨ ok a b c d f e ∨ ok a b d c e f ∨ ok a b d c f e ∨
      ok b a c d e f ∨ ok b a c d f e ∨ ok b a d c e f ∨ ok b a d c f e := by
    unfold ok; grind
  rcases h with h|h|h|h|h|h|h|h
  · exact ⟨a,b,c,d,e,f,rfl,rfl,rfl,h⟩
  · exact ⟨a,b,c,d,f,e,rfl,rfl,pair_comm _ _,h⟩
  · exact ⟨a,b,d,c,e,f,rfl,pair_comm _ _,rfl,h⟩
  · exact ⟨a,b,d,c,f,e,rfl,pair_comm _ _,pair_comm _ _,h⟩
  · exact ⟨b,a,c,d,e,f,pair_comm _ _,rfl,rfl,h⟩
  · exact ⟨b,a,c,d,f,e,pair_comm _ _,rfl,pair_comm _ _,h⟩
  · exact ⟨b,a,d,c,e,f,pair_comm _ _,pair_comm _ _,rfl,h⟩
  · exact ⟨b,a,d,c,f,e,pair_comm _ _,pair_comm _ _,pair_comm _ _,h⟩

theorem three_pairs (hr : M.eRank = 2) {A B C : Set α}
    (ha : M.IsBase A) (hb : M.IsBase B) (hc : M.IsBase C) :
    ∃ x y u v s t, A = {x,y} ∧ B = {u,v} ∧ C = {s,t} ∧
      M.IsBase {x,t} ∧ M.IsBase {y,u} ∧ M.IsBase {v,s} := by
  obtain ⟨a,b,rfl,h1⟩ := pair_enum hr ha
  obtain ⟨c,d,rfl,h2⟩ := pair_enum hr hb
  obtain ⟨e,f,rfl,h3⟩ := pair_enum hr hc
  obtain ⟨x,y,u,v,s,t,hA,hB,hC,hx,hy,hv⟩ := orient (key M) a b c d e f h1 h2 h3
  rw [hA] at ha; rw [hB] at hb; rw [hC] at hc
  refine ⟨x,y,u,v,s,t,hA,hB,hC,?_,?_,?_⟩
  · exact pair_base hr (ha.indep.isNonloop_of_mem (by simp))
      (hc.indep.isNonloop_of_mem (by simp)) hx
  · exact pair_base hr (ha.indep.isNonloop_of_mem (by simp))
      (hb.indep.isNonloop_of_mem (by simp)) hy
  · exact pair_base hr (hb.indep.isNonloop_of_mem (by simp))
      (hc.indep.isNonloop_of_mem (by simp)) hv

end Rota.Split
