import Domination.HighDegree

namespace Domination

theorem batch_companion (G : SimpleGraph n) (D A : List (Fin n)) (x : Fin n)
    (hx : x ∈ white G D) (hc : covers G A x = true) : x ∈ newlyCovered G D A :=
  List.mem_filter.mpr ⟨hx,hc⟩

private def cash (r : Row) (G : SimpleGraph n) (D A : List (Fin n)) (k : Nat) (u : Fin n) :=
  (r.params.w - r.params.b (whiteDegree G (white G (A++D)) u)) +
    (r.params.d-whiteDegree G (white G D) u)*r.params.stageRate k

/-- One star inside a larger move. The specified neighbor touches a second
    newly covered vertex and therefore earns a second blue-weight decrement. -/
private theorem batch_star (r : Row) (G : SimpleGraph n) (D A : List (Fin n)) (k : Nat)
    (hw : ∀ x ∈ white G D, whiteDegree G (white G D) x ≤ k)
    (v a y : Fin n) (hv : v ∈ white G D) (hsel : v ∈ A) (hk : whiteDegree G (white G D) v = k)
    (ha : a ∈ (white G D).filter (G.adj v)) (hy : y ∈ newlyCovered G D A)
    (hne : v ≠ y) (hay : G.adj a y = true) :
    r.params.w + k*(r.params.w-r.params.b (k-1)) + (k+1)*((r.params.d-k)*r.params.stageRate k) +
       (r.params.b (k-1)-r.params.b (k-2)) ≤ sumOver (newlyCovered G D [v]) (cash r G D A k) := by
  let N := (white G D).filter (G.adj v)
  let gap := r.params.b (k-1)-r.params.b (k-2)
  let base := (r.params.w-r.params.b (k-1))+(r.params.d-k)*r.params.stageRate k
  have vU := batch_companion G D A v hv ((covers_iff G A v).mpr (Or.inl hsel))
  have hs : ∀ x ∈ N, base + (if x=a then gap else 0) ≤ cash r G D A k x := by
    intro x hx
    obtain ⟨hwhite,hvx⟩ := List.mem_filter.mp hx
    have old := hw x hwhite
    have hxv := (G.symm x v).trans hvx
    unfold cash base
    by_cases he : x=a
    · subst x
      have hh := two_lost_neighbors G D A a v y vU hy hne hxv hay
      have hg := extra_white_loss r (show whiteDegree G (white G (A++D)) a ≤ k-2 by omega)
      have hd := Nat.mul_le_mul_right (r.params.stageRate k)
        (show r.params.d-k ≤ r.params.d-whiteDegree G (white G D) a by omega)
      simp only [↓reduceIte]
      unfold gap
      omega
    · have hh := one_lost_neighbor G D A x v vU hxv
      simpa only [he,↓reduceIte,Nat.add_zero] using
        white_neighbor_credit r k _ _ old (show whiteDegree G (white G (A++D)) x ≤ k-1 by omega)
  have hlo := sumOver_le N hs
  have hN : N.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_finRange n))
  rw [sumOver_add, sumOver_const, single_sum N hN a ha] at hlo
  change N.length = k at hk
  rw [hk] at hlo
  rw [white_star_sum G D v hv]
  have hzero := selected_degree_zero G (A++D) v (List.mem_append_left _ hsel)
  have self : cash r G D A k v = r.params.w+(r.params.d-k)*r.params.stageRate k := by
    simp only [cash,hzero,r.blue_zero,Nat.sub_zero]
    rw [show whiteDegree G (white G D) v = k from hk]
  rw [self, Nat.add_mul, Nat.one_mul]
  unfold base at hlo
  rw [Nat.mul_comm _ k, Nat.mul_add] at hlo
  unfold N gap at hlo
  omega

theorem distance_three_good (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x) (k : Nat) (hk3 : 3 ≤ k) (hkd : k ≤ r.params.d)
    (hw : ∀ x ∈ white G D, whiteDegree G (white G D) x ≤ k)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (v a b u : Fin n) (hv : v ∈ white G D) (hu : u ∈ white G D)
    (kv : whiteDegree G (white G D) v = k) (ku : whiteDegree G (white G D) u = k)
    (ha : a ∈ (white G D).filter (G.adj v)) (hb : b ∈ (white G D).filter (G.adj u))
    (hab : G.adj a b = true)
    (apart : ∀ x ∈ white G D, covers G [v] x = true → covers G [u] x = false) :
    GoodMove r.params G D [v,u] := by
  let A := [v,u]
  let f := cash r G D A k
  have hA (x) (hx : x ∈ newlyCovered G D [v] ∨ x ∈ newlyCovered G D [u]) :
      x ∈ newlyCovered G D A := by
    obtain h | h := hx <;> obtain ⟨hx,hc⟩ := List.mem_filter.mp h <;> apply List.mem_filter.mpr
    · exact ⟨hx,by change covers G ([v]++[u]) x = true; rw [covers_append,hc]; rfl⟩
    · exact ⟨hx,by change covers G ([v]++[u]) x = true; rw [covers_append,hc]; simp⟩
  have splitSum : sumOver (newlyCovered G D A) f =
      sumOver (newlyCovered G D [v]) f + sumOver (newlyCovered G D [u]) f := by
    unfold newlyCovered
    simp only [sumOver_filter, ← sumOver_add]
    apply sumOver_congr
    intro x hx
    change (if covers G ([v]++[u]) x then f x else 0) = _
    rw [covers_append]
    cases h : covers G [v] x
    · simp
    · simp [apart x hx h]
  have ha' := newlyCovered_neighbor G D v a ha
  have hb' := newlyCovered_neighbor G D u b hb
  have distinct (x) (hx : x ∈ newlyCovered G D [v]) (y) (hy : y ∈ newlyCovered G D [u]) : x ≠ y := by
    intro he
    subst y
    have := apart x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2
    have := (List.mem_filter.mp hy).2
    simp_all
  have hv' := newlyCovered_self G D v hv
  have hu' := newlyCovered_self G D u hu
  have first := batch_star r G D A k hw v a b hv (by simp [A]) kv ha (hA b (Or.inr hb'))
    (distinct v hv' b hb') hab
  have last := batch_star r G D A k hw u b a hu (by simp [A]) ku hb (hA a (Or.inl ha'))
    (Ne.symm (distinct a ha' u hu')) ((G.symm b a).trans hab)
  have hd := uniform_drop r G D A _ hmin (fun x hx _ => stage_rate_valid r G D A k hcap x hx)
  change _ + sumOver (newlyCovered G D A) f ≤ _ at hd
  rw [splitSum] at hd
  have rate : r.params.rate (k-1) = r.params.b (k-1)-r.params.b (k-2) := by
    have ok (c : Row) : ∀ i : Fin (c.params.d+1), 3 ≤ i.val →
        c.params.rate (i.val-1) = c.params.b (i.val-1)-c.params.b (i.val-2) := by
      cases c <;> decide +kernel
    exact ok r ⟨k,by omega⟩ hk3
  have hp := (((head_certificates r).2 ⟨k,by omega⟩).2 hk3).2.2.1
  change 2*r.params.T+2*(k*r.params.b (k-1)) ≤ 2*((k+1)*(r.params.w+(r.params.d-k)*r.params.stageRate k))+
    (r.params.b (k-1)-r.params.b (k-2))+r.params.rate (k-1) at hp
  rw [rate,Nat.mul_add (k+1),Nat.add_mul k 1 r.params.w,Nat.one_mul] at hp
  have hmul := Nat.mul_le_mul_left k (r.blue_le_white (k-1))
  rw [Nat.mul_sub] at first last
  change _ ≤ sumOver (newlyCovered G D [v]) f at first
  change _ ≤ sumOver (newlyCovered G D [u]) f at last
  refine ⟨by simp,?_,?_⟩
  · simp [distinct v hv' u hu',fresh_white G D v hv,fresh_white G D u hu,hD]
  · change potential r.params G (A++D)+r.params.T*2 ≤ _
    omega

end Domination
