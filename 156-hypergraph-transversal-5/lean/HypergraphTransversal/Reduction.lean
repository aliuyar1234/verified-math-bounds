import HypergraphTransversal.Counting

namespace HypergraphTransversal

def shrink (H : Hypergraph n) (k : Nat) : Hypergraph n :=
  ⟨H.edges.map (List.take k), by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact (H.nodup f hf).take⟩

theorem shrink_uniform {H : Hypergraph n} (hm : MinSize H k) : Uniform (shrink H k) k := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  simp [Nat.min_eq_left (hm _ hf)]

theorem shrink_cover {H : Hypergraph n} {T} (hc : IsTransversal (shrink H k) T) :
    IsTransversal H T := by
  intro e he
  obtain ⟨v,hv,hev⟩ := hc (e.take k) (List.mem_map.mpr ⟨e,he,rfl⟩)
  exact ⟨v,hv,List.mem_of_mem_take hev⟩

def neighborhoodHypergraph (G : SimpleGraph n) : Hypergraph n :=
  ⟨(List.finRange n).map (neighbors G), by
    intro e he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    exact (List.nodup_finRange _).filter _⟩

theorem neighborhood_size (G : SimpleGraph n) : (neighborhoodHypergraph G).edges.length = n := by
  simp [neighborhoodHypergraph]

theorem neighborhood_min {G : SimpleGraph n} (hm : ∀ v, k ≤ graphDegree G v) :
    MinSize (neighborhoodHypergraph G) k := by
  intro e he
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
  exact hm v

theorem neighborhood_iff (G : SimpleGraph n) (T : List (Fin n)) :
    IsTransversal (neighborhoodHypergraph G) T ↔ IsTotalDominating G T := by
  constructor
  · intro h v
    obtain ⟨u,hu,hu'⟩ := h (neighbors G v) (List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩)
    exact ⟨u,hu,(List.mem_filter.mp hu').2⟩
  · intro h e he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨u,hu,hu'⟩ := h v
    exact ⟨u,hu,List.mem_filter.mpr ⟨List.mem_finRange _,hu'⟩⟩

theorem graph_of_affine (h : AffineBound k Q A B) (G : SimpleGraph n)
    (hm : ∀ v, k ≤ graphDegree G v) :
    ∃ T, T.Nodup ∧ IsTotalDominating G T ∧ Q*T.length ≤ (A+B)*n := by
  obtain ⟨T,ht,hc,hb⟩ := h _ (neighborhood_min hm)
  exact ⟨T,ht,(neighborhood_iff G T).mp hc, by simpa [neighborhood_size, Nat.add_mul] using hb⟩

private theorem bounded_affine {H : Hypergraph n} {V : List (Fin n)} (hv : V.Nodup)
    (support : ∀ v, v ∉ V → degree H v = 0)
    (hu : Uniform H k) (hd : MaxDegree H k) (hbase : DegreeBound k k q w)
    (hq : 0 < q) (hk : 0 < k) (w0 : w 0 = 0)
    (line : ∀ i, i ≤ k → (k*Q)*w i ≤ q*(k*A+B*i)) :
    ∃ T, T.Nodup ∧ IsTransversal H T ∧ Q*T.length ≤ A*V.length+B*H.edges.length := by
  obtain ⟨T,ht,hc,hb⟩ := hbase H hu hd
  refine ⟨T,ht,hc,?_⟩
  have bound := mass_mono (List.finRange n) (f := fun v => (k*Q)*w (degree H v))
    (g := fun v => q * ((k*A)*(if v ∈ V then 1 else 0) + B*degree H v)) (by
      intro v _
      split <;> rename_i h
      · simpa using line _ (hd v)
      · simp [support v h, w0])
  rw [mass_mul, mass_mul, mass_add, mass_mul, mass_mul, sum_degrees hu,
    indicator_size (List.nodup_finRange n) hv (fun {_} _ => List.mem_finRange _)] at bound
  change q * T.length ≤ mass (List.finRange n) (fun v => w (degree H v)) at hb
  have paid := Nat.le_trans (Nat.mul_le_mul_left (k*Q) hb) bound
  have pay : (q*k)*(Q*T.length) ≤ (q*k)*(A*V.length+B*H.edges.length) := by
    simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using paid
  exact (Nat.le_of_mul_le_mul_left pay (Nat.mul_pos hq hk))

theorem affine_of_degree_bound (hbase : DegreeBound k k q w)
    (hq : 0 < q) (hk : 0 < k) (w0 : w 0 = 0)
    (line : ∀ i, i ≤ k → (k*Q)*w i ≤ q*(k*A+B*i)) (price : Q ≤ A+B*(k+1)) :
    AffineBound k Q A B := by
  have inductionStep : ∀ {n} (V : List (Fin n)) (H : Hypergraph n), V.Nodup →
      (∀ v, v ∉ V → degree H v = 0) → Uniform H k →
      ∃ T, T.Nodup ∧ IsTransversal H T ∧ Q*T.length ≤ A*V.length+B*H.edges.length := by
    intro n V
    induction hV : V.length using Nat.strongRecOn generalizing V with
    | ind len ih =>
      intro H hv hs hu
      by_cases hd : MaxDegree H k
      · simpa [hV] using bounded_affine hv hs hu hd hbase hq hk w0 line
      · have ⟨v,hv'⟩ : ∃ v, k < degree H v := by
          apply Classical.byContradiction
          intro h
          apply hd
          intro v
          by_cases h' : k < degree H v
          · exact False.elim (h ⟨v,h'⟩)
          · omega
        have hmem : v ∈ V := by
          by_cases h : v ∈ V
          · exact h
          · have := hs v h
            omega
        let R := residual H [v]
        have hdeg : degree R v = 0 := by
          apply List.countP_eq_zero.mpr
          intro e he
          have hr := (residual_mem.mp he).2 v (by simp)
          simpa using hr
        have hr : ∀ u, u ∉ V.erase v → degree R u = 0 := by
          intro u h
          by_cases he : u = v
          · simpa [he] using hdeg
          · have hn : u ∉ V := fun hh => h ((List.mem_erase_of_ne he).mpr hh)
            have := residual_degree_le H [v] u
            have hz := hs u hn
            change degree (residual H [v]) u = 0
            omega
        have hlen := List.length_erase_of_mem hmem
        have hpos : 0 < V.length := by cases V <;> simp_all <;> omega
        obtain ⟨T,ht,hc,hb⟩ := ih (V.erase v).length (by omega) _ rfl R
          (hv.sublist List.erase_sublist) hr (residual_uniform hu _)
        obtain ⟨U,hu',hc',hl⟩ := insert_cover v ht hc
        refine ⟨U,hu',hc',?_⟩
        have hsize := residual_single_length H v
        change R.edges.length + degree H v = H.edges.length at hsize
        have he : V.length = (V.erase v).length+1 := by omega
        have hdrops := Nat.mul_le_mul_left B (show k+1 ≤ degree H v by omega)
        have hcost := Nat.mul_le_mul_left Q hl
        rw [← hsize,← hV,he,Nat.mul_add,Nat.mul_add,Nat.mul_one]
        rw [Nat.mul_add,Nat.mul_one] at hcost
        omega
  intro n H hm
  obtain ⟨T,ht,hc,hb⟩ := inductionStep (List.finRange n) (shrink H k) (List.nodup_finRange _)
    (fun v h => False.elim (h (List.mem_finRange v))) (shrink_uniform hm)
  exact ⟨T,ht,shrink_cover hc, by simpa [shrink] using hb⟩

end HypergraphTransversal

