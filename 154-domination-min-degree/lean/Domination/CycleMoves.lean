import Domination.ParallelSpecials

namespace Domination

def indexNear {L : Nat} (i j : Fin L) :=
  i=j ∨ (i.val+1)%L=j.val ∨ (j.val+1)%L=i.val

instance {L : Nat} (i j : Fin L) : Decidable (indexNear i j) := by unfold indexNear; infer_instance

private theorem next_of_mod (C : Cycle n) (i j : Fin C.len) (he : (i.val+1)%C.len=j.val) :
    C.next i = j := by
  apply Fin.ext
  unfold Cycle.next
  split
  next h => rwa [Nat.mod_eq_of_lt h] at he
  next h =>
    have eq : i.val+1=C.len := by omega
    simpa [eq] using he

theorem Cycle.covers_near (C : Cycle n) (G : SimpleGraph n) (hf : C.Follows G) {i j : Fin C.len}
    (h : indexNear i j) : covers G [C.vertex i] (C.vertex j) = true := by
  apply (covers_one G _ _).mpr
  obtain eq | eq | eq := h
  · exact Or.inl (eq ▸ rfl)
  · exact Or.inr ((next_of_mod C i j eq) ▸ hf i)
  · exact Or.inr ((G.symm _ _).trans ((next_of_mod C j i eq) ▸ hf j))

def remainingCenters {L : Nat} (i : Fin L) : List (Fin L) :=
  (List.range ((L-1)/3)).map fun t => ⟨(i.val+2+3*t)%L,Nat.mod_lt _ (by have := i.isLt; omega)⟩

theorem special_cycle_centers {L : Nat} (length : L=4 ∨ L=7) :
    ∀ i j : Fin L, j≠i → ∃ k ∈ remainingCenters i, indexNear k j := by
  obtain rfl | rfl := length <;> decide +kernel

theorem covered_block_red (G : SimpleGraph n) (D A H : List (Fin n)) (hc : ClosedWhite G D H)
    (all : ∀ x ∈ H, covers G A x = true) {x : Fin n} (hx : x ∈ H) : whiteDegree G (white G (A++D)) x=0 :=
  red_of_covered_neighbors G D A x (fun y hy => all y (hc.2 x hx y (List.mem_filter.mp hy).1 (List.mem_filter.mp hy).2))

theorem Cycle.fill_with_blue (C : Cycle n) (G : SimpleGraph n) (edges : C.Follows G)
    (len : C.len=4 ∨ C.len=7) {b : Fin n} (i : Fin C.len) (hit : G.adj b (C.vertex i)=true) :
    ∀ u ∈ C.nodes, covers G (b::(remainingCenters i).map C.vertex) u=true := by
  intro u hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  apply (covers_iff _ _ _).mpr
  by_cases eq : j=i
  · exact Or.inr ⟨b,by simp,eq ▸ hit⟩
  obtain ⟨c,hc,hn⟩ := special_cycle_centers len i j eq
  have hm : C.vertex c ∈ b::(remainingCenters i).map C.vertex :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  obtain he | ha := (covers_one G _ _).mp (C.covers_near G edges hn)
  · exact Or.inl (he ▸ hm)
  · exact Or.inr ⟨_,hm,ha⟩

theorem singleton_incidence (G : SimpleGraph n) (b x : Fin n) :
    whiteDegree G [b] x = if G.adj b x then 1 else 0 := by
  cases h : G.adj b x <;> simp [whiteDegree,G.symm x b,h]

namespace Terminal
variable {r : Row} {G : SimpleGraph n} {D : List (Fin n)}

theorem no_special_cycle (s : Terminal r G D) (C : Cycle n) (hc : (Piece.cycle C).Valid G D)
    (len : C.len=4 ∨ C.len=7) {x b : Fin n} (hx : x ∈ white G D) (kx : whiteDegree G (white G D) x=0)
    (hb : covers G D b=true) (hbx : G.adj b x=true) {y : Fin n} (hy : y ∈ C.nodes) :
    G.adj b y=false := by
  cases hby : G.adj b y
  · rfl
  · apply False.elim
    have xout : x ∉ C.nodes := fun hm => by have := hc.2.2 x hm; omega
    have hne : x≠y := fun e => xout (e ▸ hy)
    have bridge := s.bridge_white hx (hc.1 hy) kx hne ((mem_bridges G D x y b).mpr ⟨hb,hbx,hby⟩)
    obtain ⟨i,_,hiy⟩ := List.mem_map.mp hy
    let A := b::(remainingCenters i).map C.vertex
    have fill := C.fill_with_blue G hc.2.1 len i (hiy ▸ hby)
    have covx : covers G A x=true := (covers_iff _ _ _).mpr (Or.inr ⟨b,by simp [A],hbx⟩)
    let S := x::C.nodes
    have sn : S.Nodup := List.nodup_cons.mpr ⟨xout,C.nodup⟩
    have sub : S ⊆ newlyCovered G D A := by
      intro u hu
      obtain rfl | hu := List.mem_cons.mp hu
      · exact batch_companion G D A _ hx covx
      · exact batch_companion G D A u (hc.1 hu) (fill u hu)
    have hd := s.reserved_drop A S [b] sn (by simp) sub (by simpa using hb) (by
      intro u hu
      obtain rfl := List.mem_singleton.mp hu
      exact selected_degree_zero G (A++D) _ (by simp [A]))
    let p2 := r.params.rate 2
    let p3 := r.params.rate 3
    have xr : whiteDegree G (white G (A++D)) x=0 := by have := residual_degree_le G D A x; omega
    have cx : localCredit r G D A x = r.params.w+r.params.d*p2 := by
      simp only [localCredit,xr,r.blue_zero,Nat.sub_zero,isolateRate,kx,↓reduceIte,p2]
    have cc (u) (hu : u ∈ C.nodes) : localCredit r G D A u = r.params.w+(r.params.d-2)*p3 := by
      rw [localCredit,covered_block_red G D A C.nodes ((Piece.cycle C).closed hc) fill hu,r.blue_zero]
      simp [isolateRate,hc.2.2 u hu,p3]
    have exx : whiteDegree G [b] x*isolateRate r G D x = p2 := by simp [singleton_incidence,hbx,isolateRate,kx,p2]
    have exc (u) (hu : u ∈ C.nodes) : whiteDegree G [b] u*isolateRate r G D u = if u=y then p3 else 0 := by
      have hh := hc.2.2 u hu
      by_cases eq : u=y
      · subst u; simp [singleton_incidence,hby,isolateRate,hh,p3]
      · have na : G.adj b u=false := by
          cases h : G.adj b u
          · rfl
          · obtain ex | ex := bridge.2 u (List.mem_filter.mpr ⟨hc.1 hu,h⟩)
            · exact False.elim (xout (ex ▸ hu))
            · exact False.elim (eq ex)
        simp [singleton_incidence,na,eq]
    simp only [S,sumOver_cons,sumOver_nil,Nat.add_zero,bridge.1,cx,exx] at hd
    rw [sumOver_congr C.nodes cc,sumOver_const,C.length_nodes,sumOver_congr C.nodes exc,single_sum C.nodes C.nodup y hy] at hd
    have size : A.length=1+(C.len-1)/3 := by simp [A,remainingCenters,Nat.add_comm]
    have price : r.params.T*A.length+p2+p3 ≤
        (r.params.w+r.params.d*p2)+(r.params.w+(r.params.d-2)*p3)*C.len+r.params.b 2 := by
      rw [size]
      unfold p2 p3
      obtain l | l := len <;> rw [l] <;> cases r <;> decide +kernel
    have fresh (u) (hu : u ∈ A) : u ∉ D := by
      obtain rfl | hu := List.mem_cons.mp hu
      · exact white_incident G D _ (by have := bridge.1; omega)
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
        exact fresh_white G D _ (hc.1 (C.index_mem j))
    exact s.stuck _ (good_support r G D A s.distinct (by simp [A]) fresh (by omega))

end Terminal
end Domination
