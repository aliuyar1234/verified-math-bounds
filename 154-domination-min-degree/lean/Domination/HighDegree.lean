import Domination.WhiteMoves

namespace Domination

theorem newlyCovered_self (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n) (hv : v ∈ white G D) :
    v ∈ newlyCovered G D [v] := List.mem_filter.mpr ⟨hv,by simp [covers]⟩

theorem newlyCovered_neighbor (G : SimpleGraph n) (D : List (Fin n)) (v u : Fin n)
    (hu : u ∈ (white G D).filter (G.adj v)) : u ∈ newlyCovered G D [v] := by
  obtain ⟨hw,ha⟩ := List.mem_filter.mp hu
  exact List.mem_filter.mpr ⟨hw,by simp [covers,ha]⟩

theorem fresh_white (G : SimpleGraph n) (D : List (Fin n)) (x : Fin n) (hx : x ∈ white G D) :
    x ∉ D := by
  intro h
  have := (covers_iff G D x).mpr (Or.inl h)
  have := (mem_white G D x).mp hx
  simp_all

theorem white_neighbor_credit (r : Row) (k j z : Nat) (hj : j ≤ k) (hz : z ≤ k-1) :
    (r.params.w-r.params.b (k-1))+(r.params.d-k)*r.params.stageRate k ≤
      (r.params.w-r.params.b z)+(r.params.d-j)*r.params.stageRate k := by
  have := r.blue_mono hz
  have := Nat.mul_le_mul_right (r.params.stageRate k) (show r.params.d-k ≤ r.params.d-j by omega)
  omega

theorem extra_white_loss (r : Row) {k z : Nat} (hz : z ≤ k-2) :
    (r.params.w-r.params.b (k-1))+(r.params.b (k-1)-r.params.b (k-2)) ≤ r.params.w-r.params.b z := by
  have h := r.blue_mono hz
  have h' := r.blue_mono (show k-2 ≤ k-1 by omega)
  have hw := r.blue_le_white (k-1)
  omega

theorem good_of_star (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (v : Fin n) (hv : v ∈ white G D) (k s : Nat)
    (drop : potential r.params G ([v]++D) + r.params.w + k*(r.params.w-r.params.b (k-1)) +
      (k+1)*((r.params.d-k)*r.params.stageRate k)+s ≤ potential r.params G D)
    (price : r.params.T+k*r.params.b (k-1) ≤ (k+1)*(r.params.w+(r.params.d-k)*r.params.stageRate k)+s) :
    GoodMove r.params G D [v] := by
  refine ⟨by simp,by simpa using List.nodup_cons.mpr ⟨fresh_white G D v hv,hD⟩,?_⟩
  have he := Nat.mul_le_mul_left k (r.blue_le_white (k-1))
  rw [Nat.mul_add, Nat.add_mul k 1 r.params.w, Nat.one_mul] at price
  rw [Nat.mul_sub] at drop
  simp only [List.length_singleton,Nat.mul_one]
  omega

theorem mixed_good (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ u, r.params.d ≤ degree G u) (k : Nat) (hk3 : 3 ≤ k) (hkd : k ≤ r.params.d)
    (hw : ∀ u ∈ white G D, whiteDegree G (white G D) u ≤ k)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (v u : Fin n) (hv : v ∈ white G D) (hk : whiteDegree G (white G D) v = k)
    (hu : u ∈ (white G D).filter (G.adj v)) (low : whiteDegree G (white G D) u < k) :
    GoodMove r.params G D [v] := by
  let t := r.params.stageRate k
  let gap := r.params.b (k-1)-r.params.b (k-2)
  let N := (white G D).filter (G.adj v)
  let extra (x : Fin n) := if x=u then gap+t else 0
  have drop := white_star_drop r G D hmin k v hv hk hcap extra (by
    intro x hx
    obtain ⟨hwhite,ha⟩ := List.mem_filter.mp hx
    have old := hw x hwhite
    have hn := one_lost_neighbor G D [v] x v (newlyCovered_self G D v hv) (G.symm _ _ ▸ ha)
    by_cases he : x=u
    · subst x
      have hh := extra_white_loss r (show whiteDegree G (white G ([v]++D)) u ≤ k-2 by omega)
      have hd := Nat.mul_le_mul_right t
        (show r.params.d-k+1 ≤ r.params.d-whiteDegree G (white G D) u by omega)
      rw [Nat.add_mul, Nat.one_mul] at hd
      simp only [extra,↓reduceIte]
      unfold t gap at *
      omega
    · simpa only [extra,he,↓reduceIte,Nat.add_zero] using
        white_neighbor_credit r k _ _ old (show whiteDegree G (white G ([v]++D)) x ≤ k-1 by omega))
  have hN : N.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_finRange n))
  have he : sumOver N extra = gap+t := single_sum N hN u hu _
  change _ + sumOver N extra ≤ _ at drop
  rw [he] at drop
  apply good_of_star r G D hD v hv k (gap+t) drop
  have h := (((head_certificates r).2 ⟨k,by omega⟩).2 hk3).1
  simpa only [Nat.add_assoc] using h

theorem triangle_good (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ u, r.params.d ≤ degree G u) (k : Nat) (hk3 : 3 ≤ k) (hkd : k ≤ r.params.d)
    (hw : ∀ u ∈ white G D, whiteDegree G (white G D) u ≤ k)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (v a b : Fin n) (hv : v ∈ white G D) (hk : whiteDegree G (white G D) v = k)
    (ha : a ∈ (white G D).filter (G.adj v)) (hb : b ∈ (white G D).filter (G.adj v))
    (hab : G.adj a b = true) : GoodMove r.params G D [v] := by
  let N := (white G D).filter (G.adj v)
  let gap := r.params.b (k-1)-r.params.b (k-2)
  let extra (x : Fin n) := (if x=a then gap else 0)+(if x=b then gap else 0)
  have ne {i j : Fin n} (h : G.adj i j = true) : i ≠ j := by
    intro he
    subst j
    simp [G.loopless] at h
  have hab' := ne hab
  have drop := white_star_drop r G D hmin k v hv hk hcap extra (by
    intro x hx
    obtain ⟨hwhite,hvx⟩ := List.mem_filter.mp hx
    have old := hw x hwhite
    have hxv : G.adj x v = true := G.symm _ _ ▸ hvx
    have hbonus (y : Fin n) (hy : y ∈ N) (hxy : G.adj x y = true) :
        (r.params.w-r.params.b (k-1))+(r.params.d-k)*r.params.stageRate k+gap ≤
        (r.params.w-r.params.b (whiteDegree G (white G ([v]++D)) x))+
        (r.params.d-whiteDegree G (white G D) x)*r.params.stageRate k := by
      have h := two_lost_neighbors G D [v] x v y (newlyCovered_self G D v hv)
        (newlyCovered_neighbor G D v y hy) (ne (List.mem_filter.mp hy).2) hxv hxy
      have hz := extra_white_loss r (show whiteDegree G (white G ([v]++D)) x ≤ k-2 by omega)
      have hd := Nat.mul_le_mul_right (r.params.stageRate k)
        (show r.params.d-k ≤ r.params.d-whiteDegree G (white G D) x by omega)
      unfold gap
      omega
    by_cases he : x=a
    · subst x
      simpa only [extra,hab',↓reduceIte,Nat.add_zero] using hbonus b hb hab
    · by_cases hf : x=b
      · subst x
        simpa only [extra,he,↓reduceIte,Nat.zero_add] using hbonus a ha (G.symm _ _ ▸ hab)
      · have hh := one_lost_neighbor G D [v] x v (newlyCovered_self G D v hv) hxv
        simpa only [extra,he,hf,↓reduceIte,Nat.add_zero] using
          white_neighbor_credit r k _ _ old (show whiteDegree G (white G ([v]++D)) x ≤ k-1 by omega))
  have hN : N.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (List.nodup_finRange n))
  have he : sumOver N extra = 2*gap := by
    unfold extra
    rw [sumOver_add, single_sum N hN a ha, single_sum N hN b hb]
    omega
  change _ + sumOver N extra ≤ _ at drop
  rw [he] at drop
  apply good_of_star r G D hD v hv k (2*gap) drop
  exact (((head_certificates r).2 ⟨k,by omega⟩).2 hk3).2.1

end Domination
