import Domination.Layers

namespace Domination

@[simp] theorem potential_support_append (P : Params) (G : SimpleGraph n) (D C : List (Fin n)) :
    potential P G (support C ++ D) = potential P G (C++D) := by
  simp only [potential,white_append,covers_support]

theorem good_support (r : Row) (G : SimpleGraph n) (D C : List (Fin n)) (hD : D.Nodup)
    (hne : C ≠ []) (fresh : ∀ x ∈ C, x ∉ D)
    (hd : potential r.params G (C++D) + r.params.T*C.length ≤ potential r.params G D) :
    GoodMove r.params G D (support C) := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil C hne
  refine ⟨fun h => ?_,?_,?_⟩
  · have hh := (mem_support C c).mpr hc
    rw [h] at hh
    contradiction
  · exact List.nodup_append.mpr ⟨support_nodup C,hD,fun x hx y hy he =>
      fresh x ((mem_support C x).mp hx) (he ▸ hy)⟩
  · rw [potential_support_append]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (support_length C)) _) hd

namespace RegularBlock
variable {G : SimpleGraph n} {D H : List (Fin n)} {k : Nat}

theorem almost_cover_drop (h : RegularBlock G D H k) (r : Row) (C : List (Fin n))
    (hmin : ∀ x, r.params.d ≤ degree G x)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (one : (H.filter (fun x => !(covers G C x))).length ≤ 1) :
    potential r.params G (C++D) + (H.length-1)*(r.params.w+(r.params.d-k)*r.params.stageRate k) ≤
      potential r.params G D + k*r.params.b 1 := by
  let L := H.filter (covers G C)
  let rest := H.filter fun x => !(covers G C x)
  let U := newlyCovered G D C
  let f (x : Fin n) := (r.params.w-r.params.b (whiteDegree G (white G (C++D)) x))+
    (r.params.d-whiteDegree G (white G D) x)*r.params.stageRate k
  let unit := r.params.w+(r.params.d-k)*r.params.stageRate k
  obtain ⟨y,hy,only⟩ : ∃ y ∈ H, ∀ z ∈ rest, z=y := by
    have sub : rest ⊆ H := List.filter_sublist.subset
    change rest.length ≤ 1 at one
    generalize rest = l at one sub ⊢
    cases l with
    | nil =>
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil H h.nonempty
      exact ⟨y,hy,by simp⟩
    | cons y ys =>
      have hz : ys = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at one; omega)
      subst ys
      exact ⟨y,sub (by simp),by simp⟩
  have oneNeighbor (x) (hx : x ∈ H) : ((white G (C++D)).filter (G.adj x)) ⊆ [y] := by
    intro z hz
    obtain ⟨hz,hxz⟩ := List.mem_filter.mp hz
    have zH := h.closed.2 x hx z ((white_sublist G C D).subset hz) hxz
    have hcov := (mem_white G (C++D) z).mp hz
    rw [covers_append] at hcov
    exact List.mem_singleton.mpr (only z (List.mem_filter.mpr ⟨zH,by simp_all⟩))
  have bnd (x) (hx : x ∈ L) : unit ≤ f x + (if G.adj y x then r.params.b 1 else 0) := by
    have hxH := (List.mem_filter.mp hx).1
    have kx := h.regular x hxH
    have sub := oneNeighbor x hxH
    have nd : ((white G (C++D)).filter (G.adj x)).Nodup :=
      List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_finRange n))
    have cap : whiteDegree G (white G (C++D)) x ≤ 1 := nd.length_le_of_subset sub
    have hb := r.blue_mono cap
    have hbw := r.blue_le_white (whiteDegree G (white G (C++D)) x)
    unfold f unit
    rw [kx]
    cases ha : G.adj y x with
    | false =>
      have hn : whiteDegree G (white G (C++D)) x = 0 := by
        apply List.length_eq_zero_iff.mpr
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        have he := List.mem_singleton.mp (sub hz)
        subst z
        have := (List.mem_filter.mp hz).2
        simp_all [G.symm x y]
      rw [hn,r.blue_zero]
      simp
    | true => simp only [↓reduceIte]; omega
  have hsum := sumOver_le L bnd
  rw [sumOver_const,sumOver_add,sumOver_indicator] at hsum
  have hdebit := Nat.mul_le_mul_right (r.params.b 1)
    (Nat.le_trans ((List.filter_sublist (p := covers G C) (l := H)).filter (G.adj y)).length_le
      (Nat.le_of_eq (h.internal_degree hy)))
  have st : L ⊆ U := by
    intro x hx
    obtain ⟨hh,hc⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨h.closed.1 hh,hc⟩
  have hs := sumOver_subset L U (List.filter_sublist.nodup h.nodup)
    (List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_finRange n))) st f
  have hg := uniform_drop r G D C _ hmin (fun x hx _ => stage_rate_valid r G D C k hcap x hx)
  change _ + sumOver U f ≤ _ at hg
  have sz := complementary_length H (covers G C)
  change L.length + _ = _ at sz
  have hmul := Nat.mul_le_mul_right unit (show H.length-1 ≤ L.length by omega)
  change (L.filter (G.adj y)).length * _ ≤ _ at hdebit
  rw [Nat.mul_comm unit L.length] at hsum
  change _ + (H.length-1)*unit ≤ _
  omega

theorem sparse_exception_good (h : RegularBlock G D H k) (r : Row) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (hkd : k ≤ r.params.d) (ex : (k=3 ∧ H.length=8) ∨ (k=4 ∧ H.length=12)) :
    ∃ A, GoodMove r.params G D A := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil H h.nonempty
  have sparse : (k-1)*k < 2*(H.length-k-1) := by
    rcases ex with h | h <;> rw [h.1,h.2] <;> decide
  obtain ⟨x,hx,common⟩ := h.singleton_common_of_sparse hv sparse
  have size := h.pair_footprint hv hx
  rw [common] at size
  have hxH := (second_nonadj hx).1
  let rest := H.filter (fun z => !covers G [v,x] z)
  have he := complementary_length H (covers G [v,x])
  change _+rest.length = _ at he
  obtain ⟨C,hC,hne,hcost,hrem⟩ : ∃ C : List (Fin n), C ⊆ H ∧ C ≠ [] ∧ C.length ≤ k-1 ∧
      (H.filter fun z => !(covers G C z)).length ≤ 1 := by
    rcases ex with ⟨hk,hm⟩ | ⟨hk,hm⟩
    · exact ⟨[v,x],by simpa using And.intro hv hxH,by simp,by simp [hk],by change rest.length ≤ 1; omega⟩
    · have hlen : rest.length = 3 := by omega
      obtain ⟨a,b,c,heq⟩ : ∃ a b c, rest = [a,b,c] := by
        generalize rest = l at hlen ⊢
        cases l with
        | nil => simp at hlen
        | cons a l => cases l with
          | nil => simp at hlen
          | cons b l => cases l with
            | nil => simp at hlen
            | cons c l =>
              have hl : l=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
              exact ⟨a,b,c,by simp [hl]⟩
      have sub : rest ⊆ H := List.filter_sublist.subset
      obtain ⟨u,hu,hua,hub⟩ := h.diameter a (sub (by simp [heq])) b (sub (by simp [heq]))
      refine ⟨[v,x]++[u],by simpa using And.intro hv (And.intro hxH hu),by simp,by simp [hk],?_⟩
      have eq : H.filter (fun z => !covers G ([v,x]++[u]) z) =
          rest.filter (fun z => !covers G [u] z) := by
        unfold rest
        rw [List.filter_filter]
        apply List.filter_congr
        intro z _
        rw [covers_append]
        simp [Bool.and_comm]
      rw [eq,heq]
      cases hc : covers G [u] c <;> simp [hua,hub,hc]
  have drop := h.almost_cover_drop r C hmin hcap hrem
  have price : (k-1)*r.params.T+k*r.params.b 1 ≤
      (H.length-1)*(r.params.w+(r.params.d-k)*r.params.stageRate k) := by
    rcases ex with ⟨hk,hm⟩ | ⟨hk,hm⟩ <;> rw [hk,hm] <;> cases r <;> decide +kernel
  have hb := Nat.mul_le_mul_right r.params.T hcost
  refine ⟨support C,good_support r G D C hD hne (fun u hu => fresh_white G D u (h.closed.1 (hC hu))) ?_⟩
  rw [Nat.mul_comm r.params.T C.length]
  omega

end RegularBlock
end Domination
