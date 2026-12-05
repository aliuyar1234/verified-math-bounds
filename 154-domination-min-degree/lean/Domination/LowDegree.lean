import Domination.Components

namespace Domination

theorem residual_degree_le (G : SimpleGraph n) (D A : List (Fin n)) (x : Fin n) :
    whiteDegree G (white G (A++D)) x ≤ whiteDegree G (white G D) x :=
  ((white_sublist G A D).filter (G.adj x)).length_le

theorem white_nodup (G : SimpleGraph n) (D : List (Fin n)) : (white G D).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange n)

theorem white_incident (G : SimpleGraph n) (D : List (Fin n)) (x : Fin n)
    (h : 0 < whiteDegree G (white G D) x) : x ∉ D := by
  intro hx
  have := selected_degree_zero G D x hx
  omega

private theorem marked_lower (l : List α) [DecidableEq α] (hn : l.Nodup) (a : α) (ha : a ∈ l)
    (f : α → Nat) (base top : Nat) (hb : ∀ x ∈ l, base ≤ f x) (ht : top ≤ f a) :
    base*l.length + (top-base) ≤ sumOver l f := by
  have h := sumOver_le l (f := fun x => base+(if x=a then top-base else 0)) (g := f) (by
    intro x hx
    by_cases he : x=a
    · subst x
      simp only [↓reduceIte]
      have := hb a hx
      omega
    · simpa only [he,↓reduceIte,Nat.add_zero] using hb x hx)
  rwa [sumOver_add,sumOver_const,single_sum l hn a ha] at h

theorem path_good (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x)
    (hwhite : ∀ x ∈ white G D, whiteDegree G (white G D) x ≤ 2)
    (hblue : ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ 3)
    (v a : Fin n) (hv : v ∈ white G D) (kv : whiteDegree G (white G D) v = 2)
    (ha : a ∈ (white G D).filter (G.adj v)) (ka : whiteDegree G (white G D) a = 1) :
    GoodMove r.params G D [v] := by
  let t := r.params.rate 3
  let N := (white G D).filter (G.adj v)
  let f (x : Fin n) := (r.params.w - r.params.b (whiteDegree G (white G ([v]++D)) x))+
    (r.params.d-whiteDegree G (white G D) x)*t
  have h3 : 3 ≤ r.params.d := by cases r <;> decide
  have hb := uniform_drop r G D [v] t hmin (fun x hx _ => rate_budget_of_cap r G D [v] x h3 (hblue x hx))
  change _ + sumOver (newlyCovered G D [v]) f ≤ _ at hb
  rw [white_star_sum G D v hv] at hb
  let base := (r.params.w-r.params.b 1)+(r.params.d-2)*t
  let top := r.params.w+(r.params.d-1)*t
  have bound (x) (hx : x ∈ N) : base ≤ f x := by
    obtain ⟨hw,hvx⟩ := List.mem_filter.mp hx
    have old := hwhite x hw
    have hz := one_lost_neighbor G D [v] x v (newlyCovered_self G D v hv) ((G.symm x v).trans hvx)
    have h := r.blue_mono (show whiteDegree G (white G ([v]++D)) x ≤ 1 by omega)
    have ht := Nat.mul_le_mul_right t (show r.params.d-2 ≤ r.params.d-whiteDegree G (white G D) x by omega)
    unfold f base
    omega
  have hatop : top ≤ f a := by
    have hz := one_lost_neighbor G D [v] a v (newlyCovered_self G D v hv) ((G.symm a v).trans (List.mem_filter.mp ha).2)
    have he : whiteDegree G (white G ([v]++D)) a = 0 := by omega
    simp [f,top,show whiteDegree G (white G (v::D)) a = 0 from he,ka,r.blue_zero]
  have hsize := marked_lower N (List.filter_sublist.nodup (white_nodup G D)) a ha f base top bound hatop
  change N.length = 2 at kv
  rw [kv] at hsize
  have self : f v = r.params.w+(r.params.d-2)*t := by
    unfold f
    rw [selected_degree_zero G ([v]++D) v (by simp),r.blue_zero,show whiteDegree G (white G D) v = 2 from kv]
    simp
  rw [self] at hb
  have price : r.params.T ≤ r.params.w+(r.params.d-2)*t + (base*2 + (top-base)) := by
    unfold base top t
    cases r <;> decide +kernel
  change _ + (_ + sumOver N f) ≤ _ at hb
  refine ⟨by simp, by simpa using List.nodup_cons.mpr ⟨fresh_white G D v hv,hD⟩,?_⟩
  simp only [List.length_singleton,Nat.mul_one]
  omega

theorem blue_three_at_isolate_good (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x)
    (hwhite : ∀ x ∈ white G D, whiteDegree G (white G D) x ≤ 2)
    (hblue : ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ 3)
    (v a : Fin n) (hv : covers G D v = true) (kv : whiteDegree G (white G D) v = 3)
    (ha : a ∈ (white G D).filter (G.adj v)) (ka : whiteDegree G (white G D) a = 0) :
    GoodMove r.params G D [v] := by
  let t := r.params.rate 3
  let U := newlyCovered G D [v]
  let f (x : Fin n) := (r.params.w-r.params.b (whiteDegree G (white G ([v]++D)) x))+
    (r.params.d-whiteDegree G (white G D) x-1)*t
  have h3 : 3 ≤ r.params.d := by cases r <;> decide
  have hd := singleton_blue_drop r G D v hv hmin t
    (fun x hx _ _ => rate_budget_of_cap r G D [v] x h3 (hblue x hx))
  change _ + sumOver U f + _ ≤ _ at hd
  rw [kv] at hd
  let base := (r.params.w-r.params.b 2)+(r.params.d-3)*t
  let top := r.params.w+(r.params.d-1)*t
  have bound (x) (hx : x ∈ U) : base ≤ f x := by
    have old := hwhite x (List.mem_filter.mp hx).1
    have hn := residual_degree_le G D [v] x
    have hh := r.blue_mono (show whiteDegree G (white G ([v]++D)) x ≤ 2 by omega)
    have ht := Nat.mul_le_mul_right t (show r.params.d-3 ≤ r.params.d-whiteDegree G (white G D) x-1 by omega)
    unfold base f
    omega
  have hatop : top ≤ f a := by
    have hz := residual_degree_le G D [v] a
    have he : whiteDegree G (white G ([v]++D)) a = 0 := by omega
    simp [f,top,show whiteDegree G (white G (v::D)) a = 0 from he,ka,r.blue_zero]
  have hm : a ∈ U := by unfold U; rw [newlyCovered_blue G D v hv]; exact ha
  have hsize := marked_lower U (List.filter_sublist.nodup (white_nodup G D)) a hm f base top bound hatop
  have hu : U.length = 3 := by unfold U; rw [newlyCovered_blue G D v hv]; exact kv
  rw [hu] at hsize
  have price : r.params.T ≤ base*3+(top-base)+r.params.b 3 := by
    unfold base top t
    cases r <;> decide +kernel
  refine ⟨by simp, by simpa using List.nodup_cons.mpr ⟨white_incident G D v (by omega),hD⟩,?_⟩
  simp only [List.length_singleton,Nat.mul_one]
  omega

theorem blue_two_isolates_good (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ x, r.params.d ≤ degree G x)
    (hblue : ∀ x, covers G D x = true → ∀ u ∈ (white G D).filter (G.adj x),
      whiteDegree G (white G D) u = 0 → whiteDegree G (white G D) x ≤ 2)
    (v : Fin n) (hv : covers G D v = true) (kv : whiteDegree G (white G D) v = 2)
    (isolates : ∀ a ∈ (white G D).filter (G.adj v), whiteDegree G (white G D) a = 0) :
    GoodMove r.params G D [v] := by
  let t := r.params.rate 2
  let U := newlyCovered G D [v]
  let top := r.params.w+(r.params.d-1)*t
  have h2 : 2 ≤ r.params.d := by cases r <;> decide
  have hue : U = (white G D).filter (G.adj v) := newlyCovered_blue G D v hv
  have hloc (x) (hx : covers G D x = true) (_ : x ≠ v) (nh : 0 < whiteDegree G U x) :
      t*whiteDegree G U x ≤ r.params.b (whiteDegree G (white G D) x) -
        r.params.b (whiteDegree G (white G ([v]++D)) x) := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp nh)
    obtain ⟨hau,hxa⟩ := List.mem_filter.mp ha
    apply rate_budget_of_cap r G D [v] x h2
    exact hblue x hx a (List.mem_filter.mpr ⟨(List.mem_filter.mp hau).1,hxa⟩) (isolates a (hue ▸ hau))
  have hd := singleton_blue_drop r G D v hv hmin t hloc
  have he (x) (hx : x ∈ U) : (r.params.w-r.params.b (whiteDegree G (white G ([v]++D)) x))+
      (r.params.d-whiteDegree G (white G D) x-1)*t = top := by
    have hh := isolates x (hue ▸ hx)
    have hz := residual_degree_le G D [v] x
    have hnew : whiteDegree G (white G ([v]++D)) x = 0 := by omega
    rw [hnew,hh,r.blue_zero]
    simp [top]
  change _ + sumOver U _ + _ ≤ _ at hd
  rw [sumOver_congr U he,sumOver_const,hue,show ((white G D).filter (G.adj v)).length = 2 from kv,kv] at hd
  have price : r.params.T ≤ top*2+r.params.b 2 := by unfold top t; cases r <;> decide +kernel
  refine ⟨by simp, by simpa using List.nodup_cons.mpr ⟨white_incident G D v (by omega),hD⟩,?_⟩
  simp only [List.length_singleton,Nat.mul_one]
  omega

end Domination
