import Domination.RegularBlock

namespace Domination

theorem indicator_union (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length + (l.filter (fun x => p x && q x)).length =
      (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> cases hq : q x <;> simp [hp,hq] <;> omega

theorem complementary_length (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [hp] <;> omega

namespace RegularBlock

variable {G : SimpleGraph n} {D H : List (Fin n)} {k : Nat}

theorem internal_degree (h : RegularBlock G D H k) {x : Fin n} (hx : x ∈ H) :
    (H.filter (G.adj x)).length = k := by
  rw [← h.regular x hx]
  apply Nat.le_antisymm
  · exact (List.filter_sublist.nodup h.nodup).length_le_of_subset (List.filter_subset _ h.closed.1)
  · apply (List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_finRange n))).length_le_of_subset
    intro y hy
    obtain ⟨hy,ha⟩ := List.mem_filter.mp hy
    exact List.mem_filter.mpr ⟨h.closed.2 x hx y hy ha,ha⟩

theorem closed_degree (h : RegularBlock G D H k) {x : Fin n} (hx : x ∈ H) :
    (H.filter (covers G [x])).length = k+1 := by
  have he : sumOver H (fun v => if covers G [x] v then 1 else 0) =
      sumOver H (fun v => if v=x then 1 else 0) + sumOver H (fun v => if G.adj x v then 1 else 0) := by
    rw [← sumOver_add]
    apply sumOver_congr
    intro v _
    by_cases hv : v=x
    · subst v
      simp [covers,G.loopless]
    · cases ha : G.adj x v <;> simp [hv,Ne.symm hv,covers,ha]
  rw [sumOver_indicator,single_sum H h.nodup x hx,sumOver_indicator,h.internal_degree hx] at he
  omega

theorem column_degree (h : RegularBlock G D H k) {x : Fin n} (hx : x ∈ H) :
    (H.filter (fun c => covers G [c] x)).length = k+1 := by
  rw [← h.closed_degree hx]
  congr 1
  apply List.filter_congr
  intro c _
  exact Bool.eq_iff_iff.mpr ⟨covers_one_symm G,covers_one_symm G⟩

theorem split_adjacent (h : RegularBlock G D H k) {x y : Fin n} (hx : x ∈ H) (hy : y ∈ H)
    (hxy : G.adj x y = true) : (H.filter (covers G [x,y])).length = 2*k := by
  have hne : x ≠ y := by intro he; subst y; simp [G.loopless] at hxy
  have overlap : (H.filter (fun u => covers G [x] u && covers G [y] u)).length = 2 := by
    have he : sumOver H (fun u => if covers G [x] u && covers G [y] u then 1 else 0) =
        sumOver H (fun u => if u=x then 1 else 0) + sumOver H (fun u => if u=y then 1 else 0) := by
      rw [← sumOver_add]
      apply sumOver_congr
      intro u hu
      by_cases hux : u=x
      · subst u
        simp [covers,hne,(G.symm y x).trans hxy]
      · by_cases huy : u=y
        · subst u
          simp [covers,hux,hxy]
        · by_cases hxu : G.adj x u = true
          · have hyu := h.triangleFree x hx y hy u hu hxy hxu
            simp [covers,hyu,Ne.symm huy,huy,hux]
          · simp [covers,Ne.symm hux,hux,huy,hxu]
    rw [sumOver_indicator,single_sum H h.nodup x hx,single_sum H h.nodup y hy] at he
    omega
  have ht := indicator_union H (covers G [x]) (covers G [y])
  rw [overlap,h.closed_degree hx,h.closed_degree hy] at ht
  have he : covers G [x,y] = fun u => covers G [x] u || covers G [y] u := by
    funext u
    exact covers_append G [x] [y] u
  rw [he]
  omega

theorem neighbors_cover (h : RegularBlock G D H k) (hk : 0 < k) {x : Fin n} (hx : x ∈ H) :
    ∀ y ∈ H, covers G (H.filter (G.adj x)) y = true := by
  intro y hy
  obtain ⟨c,hc,hcx,hcy⟩ := h.diameter x hx y hy
  obtain he | hcx := (covers_one G c x).mp hcx
  · subst c
    obtain he | hxy := (covers_one G x y).mp hcy
    · subst y
      obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
        (show 0 < (H.filter (G.adj x)).length by rw [h.internal_degree hx]; exact hk))
      exact (covers_iff _ _ _).mpr (Or.inr ⟨u,hu,(G.symm u x).trans (List.mem_filter.mp hu).2⟩)
    · exact (covers_iff _ _ _).mpr (Or.inl (List.mem_filter.mpr ⟨hy,hxy⟩))
  · have hc' := List.mem_filter.mpr ⟨hc,(G.symm x c).trans hcx⟩
    obtain he | hcy := (covers_one G c y).mp hcy
    · exact (covers_iff _ _ _).mpr (Or.inl (he ▸ hc'))
    · exact (covers_iff _ _ _).mpr (Or.inr ⟨c,hc',hcy⟩)

theorem order_bounds (h : RegularBlock G D H k) (hk : 0 < k) :
    2*k ≤ H.length ∧ H.length ≤ k*k+1 := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil H h.nonempty
  let N := H.filter (G.adj x)
  have hn : N.length = k := h.internal_degree hx
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil N (List.length_pos_iff.mp (by omega))
  obtain ⟨hyH,hxy⟩ := List.mem_filter.mp hy
  constructor
  · rw [← h.split_adjacent hx hyH hxy]
    exact List.filter_sublist.length_le
  · let count (u : Fin n) := (N.filter (fun c => covers G [c] u)).length
    have hc (u) (hu : u ∈ H) : 1 ≤ count u := by
      have hh := h.neighbors_cover hk hx u hu
      obtain ⟨c,hc,hcu⟩ := List.any_eq_true.mp hh
      have hm : c ∈ N.filter (fun c => covers G [c] u) := List.mem_filter.mpr ⟨hc,by simpa [covers] using hcu⟩
      exact List.length_pos_iff.mpr (fun he => by rw [he] at hm; contradiction)
    have hroot : count x = k := by
      unfold count
      rw [List.filter_eq_self.mpr,hn]
      intro c hc
      exact (covers_one G c x).mpr (Or.inr ((G.symm c x).trans (List.mem_filter.mp hc).2))
    have low : 1*H.length+(k-1) ≤ sumOver H count := by
      have hsum := sumOver_le H (f := fun u => 1+(if u=x then k-1 else 0)) (g := count) (by
        intro u hu
        by_cases he : u=x
        · subst u
          simp [hroot]; omega
        · simpa only [he,↓reduceIte,Nat.add_zero] using hc u hu)
      rwa [sumOver_add,sumOver_const,single_sum H h.nodup x hx] at hsum
    let val (u c : Fin n) := if covers G [c] u then 1 else 0
    have col (u : Fin n) : count u = sumOver N (val u) := by
      simp [val,count,sumOver_indicator]
    have row (c) (hc : c ∈ N) : sumOver H (val · c) = k+1 := by
      change sumOver H (fun u => if covers G [c] u then 1 else 0) = k+1
      rw [sumOver_indicator, Nat.mul_one,h.closed_degree (List.mem_filter.mp hc).1]
    rw [sumOver_congr H (fun u _ => col u),sumOver_swap,sumOver_congr N row,sumOver_const,hn,
        Nat.add_mul,Nat.one_mul] at low
    omega

private theorem handshake (H : List α) (adj : α → α → Nat) (hs : ∀ u v, adj u v = adj v u)
    (hl : ∀ u, adj u u = 0) : ∃ t, sumOver H (fun u => sumOver H (adj u)) = 2*t := by
  induction H with
  | nil => exact ⟨0,rfl⟩
  | cons u us ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+sumOver us (adj u),?_⟩
    simp only [sumOver_cons,hl,Nat.zero_add,sumOver_add,ht]
    rw [sumOver_congr us (fun v _ => hs v u)]
    omega

theorem order_even (h : RegularBlock G D H k) : k*H.length%2=0 := by
  let adj (u v : Fin n) := if G.adj u v then 1 else 0
  obtain ⟨t,ht⟩ := handshake H adj (by intro u v; simp only [adj,G.symm u v])
    (by intro u; simp [adj,G.loopless])
  have row (u) (hu : u ∈ H) : sumOver H (adj u) = k := by
    change sumOver H (fun v => if G.adj u v then 1 else 0) = k
    rw [sumOver_indicator,Nat.mul_one,h.internal_degree hu]
  rw [sumOver_congr H row,sumOver_const] at ht
  omega

theorem ordinary_cover (h : RegularBlock G D H k) (hk : 0 < k) :
    ∃ C : List (Fin n), C ⊆ H ∧ C.length ≤ min k (2+coverSteps k H.length (H.length-2*k)) ∧
      ∀ u ∈ H, covers G C u = true := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil H h.nonempty
  let N := H.filter (G.adj x)
  have hn : N.length = k := h.internal_degree hx
  by_cases cheap : k ≤ 2+coverSteps k H.length (H.length-2*k)
  · exact ⟨N,List.filter_sublist.subset,by omega,h.neighbors_cover hk hx⟩
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil N (List.length_pos_iff.mp (by omega))
  obtain ⟨hyH,hxy⟩ := List.mem_filter.mp hy
  let missed := H.filter (fun u => !(covers G [x,y] u))
  have hl : missed.length = H.length-2*k := by
    have he := complementary_length H (covers G [x,y])
    rw [h.split_adjacent hx hyH hxy] at he
    unfold missed
    omega
  obtain ⟨C,hC,hcost,hcover⟩ := Regular.greedy_cover H missed (fun c u => covers G [c] u) k h.nonempty
    (fun u hu => h.column_degree (List.mem_filter.mp hu).1)
    (fun u hu v hv => h.diameter u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1)
  rw [hl] at hcost
  refine ⟨[x,y]++C,?_,by simp; omega,?_⟩
  · intro u hu
    obtain he | he | he := (show u=x ∨ u=y ∨ u ∈ C by simpa using hu)
    · exact he ▸ hx
    · exact he ▸ hyH
    · exact hC he
  · intro u hu
    rw [covers_append]
    cases hh : covers G [x,y] u with
    | true => rfl
    | false =>
      obtain ⟨c,hc,hcu⟩ := hcover u (List.mem_filter.mpr ⟨hu,by simp [hh]⟩)
      obtain he | ha := (covers_one G c u).mp hcu
      · exact (covers_iff G C u).mpr (Or.inl (he ▸ hc))
      · exact (covers_iff G C u).mpr (Or.inr ⟨c,hc,ha⟩)

end RegularBlock
end Domination
