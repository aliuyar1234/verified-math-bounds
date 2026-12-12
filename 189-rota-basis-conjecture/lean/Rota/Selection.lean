import Rota.Sparse

/-! Selecting two unused triples. A pair of rows that saturate the same
line within their triples must span that line in the intersection of
their planes. For distinct planes this determines the line uniquely. -/
namespace Rota.Reduction
open Set Matroid Initial Function

structure Triples (A : Color → Set Point) : Prop where
  rows : ∀ i, A i ⊆ row i
  size : ∀ i, (A i).ncard = 3

def ShareLine (M : Board) (S T : Set Point) : Prop :=
  ∃ H, rk M H ≤ 2 ∧ 2 ≤ (S ∩ H).ncard ∧ 2 ≤ (T ∩ H).ncard

namespace Triples
variable {M : Board} {A : Color → Set Point} {i j k : Color}
    (a : Triples A) (h : Input M) (hs : Sparse M)
include a h

theorem plane (i : Color) : rk M (A i) = 3 :=
  (rk_ind ((h.2 _).subset (a.rows i))).trans (a.size i)

theorem line {H : Set Point} (r : rk M H ≤ 2) (hit : 2 ≤ (A i ∩ H).ncard) :
    M.closure H ⊆ M.closure (A i) := by
  have hi := (h.2 i).subset ((inter_subset_left (t := H)).trans (a.rows i))
  have he := same_span (S := A i ∩ H) inter_subset_right (by rw [rk_ind hi]; omega)
  rw [← he]
  exact M.closure_subset_closure inter_subset_left

theorem intersection (s : ShareLine M (A i) (A j)) :
    2 ≤ (A i ∩ (M.closure (A i) ∩ M.closure (A j))).ncard ∧
    2 ≤ (A j ∩ (M.closure (A i) ∩ M.closure (A j))).ncard := by
  obtain ⟨H,r,x,y⟩ := s
  have sub := (h.inside H).trans (subset_inter (a.line h r x) (a.line h r y))
  exact ⟨x.trans (ncard_le_ncard (inter_subset_inter_right _ sub)),
    y.trans (ncard_le_ncard (inter_subset_inter_right _ sub))⟩

include hs

theorem no_three {H : Set Point} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 4) (r : rk M H ≤ t)
    (x : t ≤ (A i ∩ H).ncard) (y : t ≤ (A j ∩ H).ncard)
    (z : t ≤ (A k ∩ H).ncard) : False := by
  have le (i : Color) : (A i ∩ H).ncard ≤ (row i ∩ H).ncard :=
    ncard_le_ncard (inter_subset_inter_left _ (a.rows i))
  have lb := ind_le ((h.2 i).subset inter_subset_left) (inter_subset_right (t := H))
  exact hs.not_three h ij ik jk (ht.trans (x.trans ((le i).trans lb))) (r.trans ht')
    (r.trans (x.trans (le i))) (r.trans (y.trans (le j))) (r.trans (z.trans (le k)))

theorem no_twins (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : M.closure (A i) = M.closure (A j))
    (y : M.closure (A i) = M.closure (A k)) : False := by
  have l (u : Color) : 3 ≤ (A u ∩ M.closure (A u)).ncard := by
    rw [inter_eq_self_of_subset_left (h.inside _),a.size]
  exact a.no_three h hs ij ik jk (t := 3) (by decide) (by decide)
    (by rw [rk_cl,a.plane h]) (l i) (by rw [x]; exact l j) (by rw [y]; exact l k)

theorem one_partner (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (x : M.closure (A i) = M.closure (A j))
    (y : M.closure (A i) ≠ M.closure (A k))
    (p : ShareLine M (A i) (A k)) (q : ShareLine M (A j) (A k)) : False := by
  have r := low_inter (a.plane h i) (a.plane h k) y
  have u := a.intersection h p
  have v := a.intersection h q
  rw [← x] at v
  exact a.no_three h hs ij ik jk (by decide : 1 ≤ 2) (by decide) (by omega) u.1 v.1 u.2

theorem different_partner (all : Injective (fun i => M.closure (A i))) (i : Color) :
    ∃ j, j ≠ i ∧ ¬ ShareLine M (A i) (A j) := by
  classical
  by_contra! contra
  have pick (j : Color) (hj : j ≠ i) : ∃ x ∈ A i,
      2 ≤ (A j ∩ M.closure (A i \ {x})).ncard := by
    let H := M.closure (A i) ∩ M.closure (A j)
    obtain ⟨u,v⟩ := a.intersection h (contra j hj)
    have r : rk M H < 3 := low_inter (a.plane h i) (a.plane h j) (all.ne hj.symm)
    have hi := (h.2 i).subset ((inter_subset_left (t := H)).trans (a.rows i))
    have l := ind_le hi inter_subset_right
    have hc : (A i ∩ H).ncard = 2 := by change 2 ≤ (A i ∩ H).ncard at u; omega
    obtain ⟨x,hx⟩ := ncard_eq_one.mp (show (A i \ (A i ∩ H)).ncard = 1 by
      rw [ncard_sdiff inter_subset_left,a.size,hc])
    have hx' : x ∈ A i \ (A i ∩ H) := hx.symm ▸ mem_singleton _
    have he : A i \ {x} = A i ∩ H := by rw [← hx]; grind
    refine ⟨x,hx'.1,?_⟩
    rw [he,same_span (S := A i ∩ H) inter_subset_right (by rw [rk_ind hi,hc]; omega)]
    exact v.trans (ncard_le_ncard (inter_subset_inter_right _ (h.inside H)))
  choose! f hf hr using pick
  have inj : InjOn f (univ \ {i}) := by
    intro j hj k hk he
    have ji : j ≠ i := hj.2
    have ki : k ≠ i := hk.2
    by_contra jk
    have r : rk M (M.closure (A i \ {f j})) = 2 := by
      rw [rk_cl,rk_ind ((h.2 i).subset (a.rows i) |>.sdiff _),
        ncard_sdiff_singleton_of_mem (hf j ji),a.size]
    apply a.no_three h hs ji.symm ki.symm jk (by decide : 1 ≤ 2) (by decide) r.le _ (hr j ji)
      (by rw [he]; exact hr k ki)
    rw [← r,rk_cl,rk_ind (((h.2 i).subset (a.rows i)).sdiff _)]
    exact ncard_le_ncard (subset_inter sdiff_subset (h.inside _))
  have bad := ncard_le_ncard_of_injOn f (fun j hj => hf j hj.2) inj
  rw [ncard_sdiff_singleton_of_mem (mem_univ i),ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_fin,a.size] at bad
  omega

theorem select :
    ∃ d e, d ≠ e ∧ M.closure (A d) ≠ M.closure (A e) ∧ ¬ ShareLine M (A d) (A e) ∧
      InjOn (fun i => M.closure (A i)) (univ \ {d,e}) := by
  classical
  let P := fun i => M.closure (A i)
  by_cases inj : Injective P
  · obtain ⟨j,hj,b⟩ := a.different_partner h hs inj 0
    exact ⟨0,j,hj.symm,inj.ne hj.symm,b,inj.injOn⟩
  unfold Injective at inj
  push Not at inj
  obtain ⟨i,j,eq,ij⟩ := inj
  let W : Set Color := univ \ {i,j}
  have hw : W.ncard = 3 := by
    rw [show W = univ \ {i,j} from rfl,ncard_sdiff (subset_univ _),ncard_pair ij,
      ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]
  obtain ⟨u,v,w,uv,uw,vw,hw'⟩ := ncard_eq_three.mp hw
  obtain ⟨e,he,rest⟩ : ∃ e ∈ W, InjOn P (W \ {e}) := by
    have no := a.no_twins h hs uv uw vw
    rw [hw']
    change P u = P v → P u = P w → False at no
    by_cases pv : P v = P w
    · refine ⟨v, by simp, ?_⟩
      intro x hx y hy he
      simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff] at hx hy
      have uw' : P u ≠ P w := fun hu => no (hu.trans pv.symm) hu
      grind
    · refine ⟨u, by simp, ?_⟩
      intro x hx y hy he
      simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff] at hx hy
      grind
  have ie : i ≠ e := by have := he.2; grind
  have je : j ≠ e := by have := he.2; grind
  have ne : P i ≠ P e := a.no_twins h hs ij ie je eq
  have ne' : P j ≠ P e := eq ▸ ne
  have rest' (d : Color) (hd : d = i ∨ d = j) : InjOn P (univ \ {d,e}) := by
    have aux (t : Color) (ht : t ∈ W) : P i ≠ P t := by
      have := ht.2
      exact a.no_twins h hs ij (by grind) (by grind) eq
    intro x hx y hy hxy
    by_cases xw : x ∈ W
    · by_cases yw : y ∈ W
      · exact rest ⟨xw,by grind⟩ ⟨yw,by grind⟩ hxy
      have := aux x xw
      unfold W at yw; grind
    by_cases yw : y ∈ W
    · have := aux y yw
      unfold W at xw; grind
    unfold W at xw yw; grind
  by_cases p : ShareLine M (A i) (A e)
  · exact ⟨j,e,je,ne',a.one_partner h hs ij ie je eq ne p,rest' _ (.inr rfl)⟩
  exact ⟨i,e,ie,ne,p,rest' _ (.inl rfl)⟩

end Triples
end Rota.Reduction
