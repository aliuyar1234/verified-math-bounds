import FractionalChromatic.Sums

namespace FractionalChromatic.Paths

def inc (G : SimpleGraph n) (m : List (Fin n)) (j : Fin n) : Nat := m.countP (G.adj j)
def coeff (G : SimpleGraph n) (m : List (Fin n)) (j : Fin n) : Nat := inc G m j - 1
def charge (G : SimpleGraph n) (m : List (Fin n)) (j : Fin n) : Rat := coeff G m j

/-- S lists the distinct vertices of the monomial. Every vertex of S already
    has a neighbor in S. The last two inequalities record total and internal charge. -/
structure Counts (G : SimpleGraph n) (d : Nat) (m S : List (Fin n)) : Prop where
  nodup : S.Nodup
  same : ∀ v, v ∈ S ↔ v ∈ m
  linked : ∀ v ∈ S, ∃ u ∈ S, G.adj v u = true
  total : (d : Rat)*m.length ≤ vsum (charge G m) + ((d : Rat)-1)*S.length+2
  inside : (m.length : Rat)-1 ≤ sumL S (charge G m)

private theorem delta (G : SimpleGraph n) (m : List (Fin n)) (j z : Fin n) :
    charge G (j::m) z = charge G m z +
      (if G.adj z j && decide (0 < inc G m z) then 1 else 0) := by
  unfold charge coeff
  have eqn : inc G (j::m) z = inc G m z + (if G.adj z j then 1 else 0) := List.countP_cons
  rw [eqn]
  cases G.adj z j <;> cases inc G m z <;> simp [Rat.natCast_add] <;> grind

private theorem charge_mono (G : SimpleGraph n) (m : List (Fin n)) (j z : Fin n) :
    charge G m z ≤ charge G (j::m) z := by
  rw [delta]; split <;> grind

private theorem gain_at (G : SimpleGraph n) (m : List (Fin n)) {j u : Fin n}
    (hu : 0 < inc G m u) (edge : G.adj u j = true) :
    charge G (j::m) u = charge G m u + 1 := by simp [delta, edge, hu]

private theorem grows (G : SimpleGraph n) (m L : List (Fin n)) (hL : L.Nodup)
    {j u : Fin n} (hu : u ∈ L) (hi : 0 < inc G m u) (edge : G.adj u j = true) :
    sumL L (charge G m) + 1 ≤ sumL L (charge G (j::m)) := by
  have hs : sumL L (fun z => if z = u then (1 : Rat) else 0) = 1 := by
    simpa [hu] using sumL_single L hL u (fun _ => 1)
  rw [← hs, ← sumL_add]
  apply sumL_le
  intro z _
  by_cases e : z = u
  · subst z; simp [gain_at G m hi edge]
  · simpa [e, Rat.add_zero] using charge_mono G m j z

theorem initial (G : SimpleGraph n) (d : Nat) (reg : ∀ i, degree G i = d)
    {v y z : Fin n} (vy : G.adj v y = true) (yz : G.adj y z = true) (vz : v ≠ z) :
    Counts G d [v,y,y,z] [v,y,z] := by
  have yv : G.adj y v = true := (G.symm y v).trans vy
  have zy : G.adj z y = true := (G.symm z y).trans yz
  have ne₁ : v ≠ y := by intro e; subst v; rw [G.loopless] at vy; contradiction
  have ne₂ : y ≠ z := by intro e; subst z; rw [G.loopless] at yz; contradiction
  let m := [v,y,y,z]
  have cy : charge G m y = 1 := by simp [charge, coeff, inc, m, yv, yz, G.loopless]
  have cone (u : Fin n) (h : G.adj y u = true) : (1 : Rat) ≤ charge G m u := by
    have e : G.adj u y = true := (G.symm u y).trans h
    apply Rat.natCast_le_natCast.mpr
    simp [coeff, inc, m, List.countP_cons, e]; omega
  refine ⟨by simp [ne₁, ne₂, vz], by simp, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨y, by simp, vy⟩
    · exact ⟨v, by simp, yv⟩
    · exact ⟨y, by simp, zy⟩
  · have one := vsum_single y (fun _ => (1 : Rat))
    have num := sumL_count (List.finRange n) (G.adj y)
    change vsum (fun u => if G.adj y u then 1 else 0) = (degree G y : Rat) at num
    rw [reg] at num
    have key : (d : Rat)+1 ≤ vsum (charge G m) := by
      calc
        _ = vsum (fun u => if G.adj y u then 1 else 0) +
              vsum (fun u => if u = y then 1 else 0) := by rw [num, one]
        _ ≤ _ := ?_
      unfold vsum; rw [← sumL_add]
      apply sumL_le; intro u _
      by_cases e : u = y
      · subst u; simp [G.loopless, cy]; grind
      · cases h : G.adj y u
        · simp [e, Rat.zero_add]; exact Rat.natCast_nonneg
        · simpa [e, Rat.add_zero] using cone u h
    change (d : Rat)*4 ≤ vsum (charge G m) + ((d : Rat)-1)*3 + 2
    grind
  · have hv := cone v yv
    have hz := cone z yz
    change (4 : Rat)-1 ≤ charge G m v + (charge G m y + (charge G m z + 0))
    grind

theorem extend (G : SimpleGraph n) (d : Nat) (reg : ∀ i, degree G i = d)
    {m S : List (Fin n)} (h : Counts G d m S) (j : Fin n) (hj : 0 < coeff G m j) :
    Counts G d (j::m) (if j ∈ S then S else j::S) := by
  have has (v : Fin n) (hv : v ∈ S) : 0 < inc G m v := by
    obtain ⟨u, hu, e⟩ := h.linked v hv
    exact List.countP_pos_iff.mpr ⟨u, (h.same u).mp hu, e⟩
  have hj' : 0 < inc G m j := by unfold coeff at hj; omega
  obtain ⟨u, humo, ju⟩ := List.countP_pos_iff.mp hj'
  have hu := (h.same u).mpr humo
  have uj : G.adj u j = true := (G.symm u j).trans ju
  have growI := grows G m S h.nodup hu (has u hu) uj
  have growT := grows G m (List.finRange n) (List.nodup_finRange _) (List.mem_finRange u) (has u hu) uj
  have ht := h.total
  have hi := h.inside
  split
  next inS =>
    have exactGain : vsum (charge G (j::m)) = vsum (charge G m) + (d : Rat) := by
      have count := sumL_count (List.finRange n) (G.adj j)
      change vsum (fun z => if G.adj j z then 1 else 0) = (degree G j : Rat) at count
      rw [reg] at count
      rw [← count]; unfold vsum; rw [← sumL_add]
      apply sumL_congr; intro z _
      rw [delta, G.symm z j]
      cases he : G.adj j z
      · simp
      · have hk : 0 < inc G m z := List.countP_pos_iff.mpr
          ⟨j, (h.same j).mp inS, (G.symm z j).trans he⟩
        simp [hk]
    refine ⟨h.nodup, ?_, h.linked, ?_, ?_⟩
    · intro v; simp [← h.same]; grind
    · simp [exactGain]; grind
    · simp; grind
  next fresh =>
    refine ⟨List.nodup_cons.mpr ⟨fresh, h.nodup⟩, ?_, ?_, ?_, ?_⟩
    · intro v; simp [h.same]
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hold
      · exact ⟨u, List.mem_cons_of_mem _ hu, ju⟩
      · obtain ⟨x, hx, e⟩ := h.linked v hold
        exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
    · change vsum (charge G m)+1 ≤ vsum (charge G (j::m)) at growT
      simp only [List.length_cons, Rat.natCast_add]; grind
    · have hcharge : (1 : Rat) ≤ charge G m j := Rat.natCast_le_natCast.mpr hj
      have hnew := charge_mono G m j j
      simp; grind

end FractionalChromatic.Paths
