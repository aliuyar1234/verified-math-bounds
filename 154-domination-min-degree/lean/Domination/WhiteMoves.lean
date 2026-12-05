import Domination.BlueMoves

namespace Domination

theorem uniform_drop (r : Row) (G : SimpleGraph n) (D A : List (Fin n)) (t : Nat)
    (hmin : ∀ u, r.params.d ≤ degree G u)
    (ht : ∀ x, covers G D x = true → 0 < whiteDegree G (newlyCovered G D A) x →
      t*whiteDegree G (newlyCovered G D A) x ≤
        r.params.b (whiteDegree G (white G D) x) - r.params.b (whiteDegree G (white G (A++D)) x)) :
    potential r.params G (A++D) + sumOver (newlyCovered G D A) (fun u =>
      (r.params.w - r.params.b (whiteDegree G (white G (A++D)) u)) +
        (r.params.d-whiteDegree G (white G D) u)*t) ≤ potential r.params G D := by
  let B := (List.finRange n).filter (covers G D)
  let U := newlyCovered G D A
  have hb := incidence_budget r G D A (fun _ => t) (fun _ => 0) (by
    intro x hx
    by_cases h : 0 < whiteDegree G U x
    · simpa only [Nat.add_zero] using ht x hx h
    · have hzero : whiteDegree G U x = 0 := by omega
      change _*whiteDegree G U x+0 ≤ _
      simp [hzero])
  have lower (u : Fin n) : (r.params.d-whiteDegree G (white G D) u)*t ≤
      sumOver B (fun v => if G.adj v u then t else 0) := by
    have sym : (fun v => G.adj v u) = G.adj u := funext (fun v => G.symm v u)
    rw [sumOver_indicator B (fun v => G.adj v u), sym]
    apply Nat.mul_le_mul_right
    have := blue_degree_at_white G D u
    have := hmin u
    unfold B
    omega
  have hs := sumOver_le U (fun u _ => Nat.add_le_add_left (lower u)
    (r.params.w-r.params.b (whiteDegree G (white G (A++D)) u)))
  unfold U B at hs
  simp only [sumOver_const, Nat.zero_mul, Nat.add_zero] at hb
  omega

theorem stage_rate_valid (r : Row) (G : SimpleGraph n) (D A : List (Fin n)) (k : Nat)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (x : Fin n) (hx : covers G D x = true) :
    r.params.stageRate k * whiteDegree G (newlyCovered G D A) x ≤
      r.params.b (whiteDegree G (white G D) x) - r.params.b (whiteDegree G (white G (A++D)) x) := by
  by_cases hk : k < r.params.d
  · simpa only [Params.stageRate,hk,↓reduceIte] using
      rate_budget_of_cap r G D A x (show k+1 ≤ r.params.d by omega) (hcap hk x hx)
  · simp [Params.stageRate,hk]

theorem white_star_sum (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n)
    (hv : v ∈ white G D) (f : Fin n → Nat) :
    sumOver (newlyCovered G D [v]) f =
      f v + sumOver ((white G D).filter (G.adj v)) f := by
  let W := white G D
  have hn : W.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have he : sumOver W (fun x => if x=v then f x else 0) = f v := by
    apply Eq.trans _ (single_sum W hn v hv (f v))
    apply sumOver_congr
    intro x _
    by_cases hx : x=v <;> simp [hx]
  unfold newlyCovered
  rw [sumOver_filter, sumOver_filter, ← he, ← sumOver_add]
  apply sumOver_congr
  intro x _
  by_cases hx : x=v
  · subst x
    simp [covers, G.loopless]
  · simp [covers, Ne.symm hx, hx]

theorem one_lost_neighbor (G : SimpleGraph n) (D A : List (Fin n)) (x y : Fin n)
    (hy : y ∈ newlyCovered G D A) (hxy : G.adj x y = true) :
    whiteDegree G (white G (A++D)) x + 1 ≤ whiteDegree G (white G D) x := by
  have h := whiteDegree_partition G D A x
  have hm : y ∈ (newlyCovered G D A).filter (G.adj x) := List.mem_filter.mpr ⟨hy,hxy⟩
  have hl : 0 < whiteDegree G (newlyCovered G D A) x :=
    List.length_pos_iff.mpr (fun he => by rw [he] at hm; contradiction)
  omega

theorem two_lost_neighbors (G : SimpleGraph n) (D A : List (Fin n)) (x y z : Fin n)
    (hy : y ∈ newlyCovered G D A) (hz : z ∈ newlyCovered G D A) (hne : y ≠ z)
    (hxy : G.adj x y = true) (hxz : G.adj x z = true) :
    whiteDegree G (white G (A++D)) x + 2 ≤ whiteDegree G (white G D) x := by
  have h := whiteDegree_partition G D A x
  have hy' := List.mem_filter.mpr ⟨hy,hxy⟩
  have hz' := List.mem_filter.mpr ⟨hz,hxz⟩
  have hl : 2 ≤ whiteDegree G (newlyCovered G D A) x := by
    unfold whiteDegree
    generalize (newlyCovered G D A).filter (G.adj x) = l at *
    cases l with
    | nil => simp at hy'
    | cons a as => cases as with
                   | nil => simp_all
                   | cons b bs => simp
  omega

/-- At a degree-k white center, every neighbor loses at least the center.
    A per-neighbor improvement can be supplied for mixed degrees or triangles. -/
theorem white_star_drop (r : Row) (G : SimpleGraph n) (D : List (Fin n))
    (hmin : ∀ u, r.params.d ≤ degree G u) (k : Nat) (v : Fin n) (hv : v ∈ white G D)
    (hk : whiteDegree G (white G D) v = k)
    (hcap : k < r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+1)
    (extra : Fin n → Nat)
    (improve : ∀ u ∈ (white G D).filter (G.adj v),
      (r.params.w-r.params.b (k-1))+(r.params.d-k)*r.params.stageRate k+extra u ≤
        (r.params.w-r.params.b (whiteDegree G (white G ([v]++D)) u))+
        (r.params.d-whiteDegree G (white G D) u)*r.params.stageRate k) :
    potential r.params G ([v]++D) + r.params.w +
      k*(r.params.w-r.params.b (k-1)) + (k+1)*((r.params.d-k)*r.params.stageRate k) +
      sumOver ((white G D).filter (G.adj v)) extra ≤ potential r.params G D := by
  let N := (white G D).filter (G.adj v)
  have hb := uniform_drop r G D [v] _ hmin (fun x hx _ => stage_rate_valid r G D [v] k hcap x hx)
  rw [white_star_sum G D v hv, selected_degree_zero G ([v]++D) v (by simp), r.blue_zero, hk] at hb
  have hs := sumOver_le N improve
  rw [sumOver_add, sumOver_const] at hs
  change N.length = k at hk
  rw [hk,Nat.add_mul] at hs
  rw [Nat.mul_comm k, Nat.add_mul, Nat.one_mul]
  unfold N at hs
  simp only [Nat.sub_zero] at hb
  rw [Nat.mul_comm ((r.params.d-k)*r.params.stageRate k) k] at hs
  omega

end Domination
