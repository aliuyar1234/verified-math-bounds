import Domination.Incidences

namespace Domination

theorem single_sum [DecidableEq α] (l : List α) (h : l.Nodup) (v : α) (hv : v ∈ l) (a : Nat) :
    sumOver l (fun x => if x = v then a else 0) = a := by
  simpa [filter_single l h v hv] using sumOver_indicator l (fun x => decide (x=v)) a

theorem newlyCovered_blue (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n)
    (hv : covers G D v = true) :
    newlyCovered G D [v] = (white G D).filter (G.adj v) := by
  apply List.filter_congr
  intro u hu
  have hn : v ≠ u := by
    intro he
    have := (mem_white G D u).mp hu
    simp_all
  simp [covers,hn]

/-- Selecting a blue vertex earns its full weight. Each of its white
    neighbors earns its own loss and receives payments from other blues. -/
theorem singleton_blue_drop (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n)
    (hv : covers G D v = true) (hmin : ∀ u, r.params.d ≤ degree G u) (t : Nat)
    (ht : ∀ x, covers G D x = true → x ≠ v → 0 < whiteDegree G (newlyCovered G D [v]) x →
      t*whiteDegree G (newlyCovered G D [v]) x ≤
        r.params.b (whiteDegree G (white G D) x) - r.params.b (whiteDegree G (white G ([v]++D)) x)) :
    potential r.params G ([v]++D) +
      sumOver (newlyCovered G D [v]) (fun u =>
        (r.params.w - r.params.b (whiteDegree G (white G ([v]++D)) u)) +
        (r.params.d-whiteDegree G (white G D) u-1)*t) +
      r.params.b (whiteDegree G (white G D) v) ≤ potential r.params G D := by
  let B := (List.finRange n).filter (covers G D)
  let U := newlyCovered G D [v]
  let rate (x : Fin n) := if x=v then 0 else t
  let bonus (x : Fin n) := if x=v then r.params.b (whiteDegree G (white G D) v) else 0
  have budget (x : Fin n) (hx : covers G D x = true) : rate x*whiteDegree G U x + bonus x ≤
      r.params.b (whiteDegree G (white G D) x) - r.params.b (whiteDegree G (white G ([v]++D)) x) := by
    by_cases he : x=v
    · subst x
      simp [rate,bonus, r.blue_zero,
        show whiteDegree G (white G (v::D)) v = 0 from selected_degree_zero G _ _ (by simp)]
    · by_cases h : 0 < whiteDegree G U x
      · simpa only [rate,bonus,he,↓reduceIte,Nat.add_zero] using ht x hx he h
      · have hz : whiteDegree G U x = 0 := by omega
        simp [rate,bonus,he,hz]
  have hB : B.Nodup := List.filter_sublist.nodup (List.nodup_finRange n)
  have hvB : v ∈ B := List.mem_filter.mpr ⟨by simp,hv⟩
  have hb := incidence_budget r G D [v] rate bonus budget
  change _ + sumOver U _ + sumOver B bonus ≤ _ at hb
  rw [show sumOver B bonus = _ from single_sum B hB v hvB _] at hb
  have atWhite (u : Fin n) :
      (r.params.d-whiteDegree G (white G D) u-1)*t ≤
        sumOver B (fun x => if G.adj x u then rate x else 0) := by
    have hsingle := single_sum B hB v hvB t
    let pay (x : Fin n) := if G.adj x u then rate x else 0
    have hc : sumOver B (fun x => if G.adj u x then t else 0) ≤
        sumOver B pay+t := by
      suffices hh : sumOver B (fun x => if G.adj u x then t else 0) ≤
          sumOver B pay + sumOver B (fun x => if x=v then t else 0) by simpa only [hsingle] using hh
      rw [← sumOver_add]
      apply sumOver_le
      intro x _
      rw [G.symm u x]
      by_cases he : x=v <;> cases ha : G.adj x u <;> simp [pay,rate,he,ha]
    rw [sumOver_indicator] at hc
    have hd := blue_degree_at_white G D u
    change degree G u = whiteDegree G (white G D) u + (B.filter (G.adj u)).length at hd
    have hm := hmin u
    by_cases hz : r.params.d ≤ whiteDegree G (white G D) u + 1
    · have hzero : r.params.d-whiteDegree G (white G D) u-1 = 0 := by omega
      simp [hzero]
    · have hl : r.params.d-whiteDegree G (white G D) u-1+1 ≤ (B.filter (G.adj u)).length := by omega
      have hh := Nat.mul_le_mul_right t hl
      rw [Nat.add_mul, Nat.one_mul] at hh
      unfold pay at hc
      omega
  have hsum := sumOver_le U (fun u _ => Nat.add_le_add_left (atWhite u)
    (r.params.w-r.params.b (whiteDegree G (white G ([v]++D)) u)))
  change _ + sumOver U _ + _ ≤ _
  unfold B at hsum
  omega

/-- Descending-induction blue step. Above the weight cap the incidence
    rate is zero, so the selected blue may have arbitrarily many white neighbors. -/
theorem stage_blue_good (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (hmin : ∀ u, r.params.d ≤ degree G u) (k : Nat) (hk : 2 ≤ k) (hkd : k < r.params.d)
    (whiteCap : ∀ u ∈ white G D, whiteDegree G (white G D) u ≤ k)
    (blueCap : k+2 ≤ r.params.d → ∀ x, covers G D x = true → whiteDegree G (white G D) x ≤ k+2)
    (v : Fin n) (hv : covers G D v = true) (hdeg : k+2 ≤ whiteDegree G (white G D) v) :
    GoodMove r.params G D [v] := by
  let j := k+2
  let t := if j ≤ r.params.d then r.params.rate j else 0
  let U := newlyCovered G D [v]
  have hrate (x) (hx : covers G D x = true) (_ : x ≠ v) (_ : 0 < whiteDegree G U x) :
      t*whiteDegree G U x ≤ r.params.b (whiteDegree G (white G D) x) -
        r.params.b (whiteDegree G (white G ([v]++D)) x) := by
    by_cases hc : j ≤ r.params.d
    · simpa only [t,hc,↓reduceIte] using rate_budget_of_cap r G D [v] x hc (blueCap hc x hx)
    · simp [t,hc]
  have hb := singleton_blue_drop r G D v hv hmin t hrate
  have hl : U.length = whiteDegree G (white G D) v := by
    unfold U
    rw [newlyCovered_blue G D v hv]
    rfl
  let per := (r.params.w-r.params.b k)+(r.params.d-k-1)*t
  have hs : per*U.length ≤ sumOver U (fun u =>
      (r.params.w-r.params.b (whiteDegree G (white G ([v]++D)) u)) +
      (r.params.d-whiteDegree G (white G D) u-1)*t) := by
    rw [← sumOver_const U per]
    apply sumOver_le
    intro u hu
    have h := whiteCap u (List.mem_filter.mp hu).1
    have hw := ((white_sublist G [v] D).filter (G.adj u)).length_le
    change whiteDegree G (white G ([v]++D)) u ≤ whiteDegree G (white G D) u at hw
    have hh := r.blue_mono (Nat.le_trans hw h)
    have hd := Nat.mul_le_mul_right t (show r.params.d-k-1 ≤ r.params.d-whiteDegree G (white G D) u-1 by omega)
    unfold per
    omega
  have hmul := Nat.mul_le_mul_left per (show j ≤ U.length by omega)
  have bmono := r.blue_mono hdeg
  have ar := ((head_certificates r).2 ⟨k,by omega⟩).1 hk hkd
  change r.params.T+j*r.params.b k ≤ r.params.b j+j*r.params.w+j*(r.params.d-k-1)*t at ar
  have hdebit := Nat.mul_le_mul_left j (r.blue_le_white k)
  have hprice : r.params.T ≤ r.params.b j+per*j := by
    rw [Nat.mul_comm per j]
    unfold per
    rw [Nat.mul_add, Nat.mul_sub, ← Nat.mul_assoc]
    omega
  have hnot : v ∉ D := by
    intro h
    have hz := selected_degree_zero G D v h
    omega
  refine ⟨by simp, by simpa using List.nodup_cons.mpr ⟨hnot,hD⟩, ?_⟩
  change _ + r.params.T * [v].length ≤ _
  simp only [List.length_singleton, Nat.mul_one]
  change _ + sumOver U _ + _ ≤ _ at hb
  change r.params.b j ≤ _ at bmono
  omega

end Domination
