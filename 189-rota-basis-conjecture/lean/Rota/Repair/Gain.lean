import Rota.Repair.Guards
import Rota.Repair.Order

namespace Rota.Fifteen.Repair
open Set Initial Reduction Function Two
variable {M : Board} {p : Layout 5} {d s t u : ℕ} {g : Fin 3 → Color} {f : Pos → Point}

theorem sub_count (ht : t ∈ subsets s d) : pts t ⊆ pts s ∧ (pts t).ncard = d := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ht
  obtain ⟨sub,sz⟩ := List.mem_sublistsLen.mp hl
  have he (x : Pos) : x ∈ pts (code l) ↔ addr x ∈ l := code_iff l _
  have eq : addr '' pts (code l) = (l.toFinset : Set ℕ) := by
    ext n
    rw [Finset.mem_coe,List.mem_toFinset]
    constructor
    · rintro ⟨x,hx,rfl⟩; exact (he x).mp hx
    intro hn
    obtain ⟨x,rfl⟩ := allbits (List.mem_range.mp (List.mem_filter.mp (sub.subset hn)).1)
    exact ⟨x,(he x).mpr hn,rfl⟩
  have nodup : l.Nodup := (List.nodup_range.filter _).sublist sub
  refine ⟨fun x hx => (List.mem_filter.mp (sub.subset ((he x).mp hx))).2,?_⟩
  rw [← ncard_image_of_injective _ addr_inj,eq,ncard_coe_finset,List.toFinset_card_of_nodup nodup,sz]

theorem extend_test (fi : Injective f) (hm : allGood (interpretation M f) (subsets u d))
    {S : Set Point} (hs : S ⊆ f '' pts u) (le : S.ncard ≤ d) (size : d ≤ (f '' pts u).ncard) :
    M.Indep S := by
  rw [← Nat.cast_le (α := ℕ∞),(Set.toFinite _).cast_ncard_eq] at le size
  obtain ⟨T,st,tu,card⟩ := exists_superset_subset_encard_eq hs le size
  have tr : T ⊆ range f := tu.trans (image_subset_range _ _)
  have pre : f ⁻¹' T ⊆ pts u := fun x hx => fi.mem_set_image.mp (tu hx)
  obtain ⟨t,mt,eq⟩ := subset_code pre
  rw [ncard_preimage_of_injective_subset_range fi tr] at mt
  rw [← (Set.toFinite _).cast_ncard_eq,Nat.cast_inj] at card
  rw [card] at mt
  have H := hm t mt
  rw [interpretation,eq,image_preimage_eq_of_subset tr] at H
  exact H.subset st

theorem two_left (st : Stage M p 4) (gi : Injective g) (e : Equiv.Perm Color)
    (bad : g 0 ∉ good M p) (hp : pack3 s t u)
    (hs : interpretation M (window p g e) s) (ht : interpretation M (window p g e) t) :
    ∃ p', column p' (g 0) = window p g e '' pts s ∧
      column p' (g 2) = window p g e '' pts u ∧ ∀ j, j ≠ g 2 → M.Indep (column p' j) := by
  obtain ⟨p',cols,unchanged⟩ := redistribute p gi e hp
  refine ⟨p',cols 0,cols 2,fun j ne => ?_⟩
  by_cases h : j ∈ range g
  · obtain ⟨i,rfl⟩ := h
    rw [cols]
    fin_cases i
    · exact hs
    · exact ht
    exact (ne rfl).elim
  rw [unchanged j h]
  exact four_others st bad (fun eq => h ⟨0,eq.symm⟩)

theorem almost {j : Color} (ind : ∀ i, i ≠ j → M.Indep (column p i)) (r : 4 ≤ rk M (column p j)) :
    Stage M p 4 := by
  refine stage_of_count ?_ ?_
  · intro i
    by_cases ne : i = j
    · rwa [ne]
    rw [rk_ind (ind i ne),col_card]; decide
  have sub : univ \ {j} ⊆ good M p := fun i hi => ind i hi.2
  have le := ncard_le_ncard sub
  rw [ncard_sdiff_singleton_of_mem (mem_univ _),ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_fin] at le
  exact le

theorem no_gain (st : Stage M p 4) (gi : Injective g) (e : Equiv.Perm Color)
    (bad : g 0 ∉ good M p) (hd : d = 3 ∨ d = 4)
    (hn : ¬ ∃ p', Stage M p' 4 ∧ Quality M p' (d+1)) :
    NoGain d (interpretation M (window p g e)) := by
  intro s t u hp hs ht four hm
  obtain ⟨p',_,eq,rest⟩ := two_left st gi e bad hp hs ht
  have fi := window_inj p gi e
  have sz : (window p g e '' pts u).ncard = 5 := by rw [← eq,col_card]
  have ok {X} (sub : X ⊆ column p' (g 2)) (le : X.ncard ≤ d) : M.Indep X :=
    extend_test fi hm (eq ▸ sub) le (by omega)
  apply hn
  refine ⟨p',almost rest ?_,?_⟩
  · rcases hd with rfl|rfl
    · obtain ⟨x,mx,hx⟩ := four rfl
      obtain ⟨sub,size⟩ := sub_count mx
      rw [eq]
      apply le_trans _ (ind_le hx (image_mono sub))
      rw [ncard_image_of_injective _ fi,size]
    obtain ⟨X,hX,hc⟩ := exists_subset_encard_eq (s := column p' (g 2))
      (show ((4:Nat) : ℕ∞) ≤ _ by rw [column_size]; decide)
    rw [← (Set.toFinite _).cast_ncard_eq,Nat.cast_inj] at hc
    exact hc.ge.trans (ind_le (ok hX hc.le) hX)
  intro j X sub lt
  by_cases hj : j = g 2
  · subst j
    rw [← (Set.toFinite _).cast_ncard_eq,Nat.cast_lt] at lt
    exact ok sub (Nat.le_of_lt_succ lt)
  exact (rest j hj).subset sub

end Rota.Fifteen.Repair
