import Domination.CycleMoves

namespace Domination

theorem sumOver_append (l s : List α) (f : α → Nat) :
    sumOver (l++s) f = sumOver l f + sumOver s f := by simp [sumOver]

namespace Terminal
variable {G : SimpleGraph n} {D : List (Fin n)}

private theorem square_drop (s : Terminal .four G D) (A S : List (Fin n)) (b : Fin n)
    (hb : covers G D b=true) (deg : whiteDegree G (white G D) b=3) (pick : b ∈ A)
    (sn : S.Nodup) (sub : S ⊆ newlyCovered G D A) (noniso : ∀ u ∈ S, whiteDegree G (white G D) u≠0) :
    potential Row.four.params G (A++D) + sumOver S (localCredit .four G D A) + 76 ≤
      potential Row.four.params G D + 24 := by
  have hd := s.reserved_drop A S [b] sn (by simp) sub (by simpa using hb) (by
    intro u hu
    have eq := List.mem_singleton.mp hu
    exact selected_degree_zero G (A++D) u (List.mem_append_left _ (eq ▸ pick)))
  have he (u) (hu : u ∈ S) : whiteDegree G [b] u * isolateRate .four G D u = if G.adj b u then 8 else 0 := by
    cases ha : G.adj b u <;> simp [isolateRate,noniso u hu,singleton_incidence,ha] <;> rfl
  rw [sumOver_congr S he,sumOver_indicator] at hd
  have hu : S ⊆ white G D := fun _ h => (List.mem_filter.mp (sub h)).1
  have hl := (List.filter_sublist.nodup sn).length_le_of_subset (List.filter_subset (G.adj b) hu)
  change (S.filter (G.adj b)).length ≤ whiteDegree G (white G D) b at hl
  simp only [sumOver_cons,sumOver_nil,Nat.add_zero,deg] at hd
  change _ + _ + 76 ≤ _ + (S.filter (G.adj b)).length*8 at hd
  omega

/-- A degree-three blue at a square has exactly two square neighbors.
    Its third white neighbor has white degree two. -/
theorem square_hits (s : Terminal .four G D) (C : Cycle n) (hc : (Piece.cycle C).Valid G D)
    (len : C.len=4) (b : Fin n) (hb : covers G D b=true) (deg : whiteDegree G (white G D) b=3)
    (touch : 0 < (C.nodes.filter (G.adj b)).length) :
    (C.nodes.filter (G.adj b)).length=2 ∧
    ∀ x ∈ (white G D).filter (G.adj b), x ∉ C.nodes → whiteDegree G (white G D) x=2 := by
  let W := white G D
  let N := W.filter (G.adj b)
  let K := C.nodes.filter (G.adj b)
  let E := N.filter (fun x => decide (x ∉ C.nodes))
  have kn : K.Nodup := List.filter_sublist.nodup C.nodup
  have en : E.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (white_nodup G D))
  have inN (x) (hx : x ∈ E) : x ∈ N := (List.mem_filter.mp hx).1
  have out (x) (hx : x ∈ E) : x ∉ C.nodes := of_decide_eq_true (List.mem_filter.mp hx).2
  have kept : (N.filter (fun x => decide (x ∈ C.nodes))).length = K.length := by
    let L := N.filter (fun x => decide (x ∈ C.nodes))
    have Lnd : L.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup (white_nodup G D))
    have eq (x) : x ∈ L ↔ x ∈ K := by
      change x ∈ (W.filter (G.adj b)).filter _ ↔ x ∈ C.nodes.filter (G.adj b)
      simp only [List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_,ha⟩,hx⟩; exact ⟨hx,ha⟩
      · rintro ⟨hx,ha⟩; exact ⟨⟨hc.1 hx,ha⟩,hx⟩
    exact Nat.le_antisymm (Lnd.length_le_of_subset fun x h => (eq x).mp h)
      (kn.length_le_of_subset fun x h => (eq x).mpr h)
  have size : K.length+E.length=3 := by
    have ht := complementary_length N (fun x => decide (x ∈ C.nodes))
    have ex : N.filter (fun x => !decide (x ∈ C.nodes)) = E := by
      apply List.filter_congr
      intro x _
      by_cases h : x ∈ C.nodes <;> simp [h]
    rw [kept,ex] at ht
    exact ht.trans deg
  have positive (x) (hx : x ∈ N) : whiteDegree G W x≠0 :=
    fun h => by have := s.isolate_cap hb (List.mem_filter.mp hx).1 h (List.mem_filter.mp hx).2; omega
  have bnd (x) (hx : x ∈ N) : whiteDegree G W x ≤ 2 := s.white_cap x (List.mem_filter.mp hx).1
  have cfresh := white_incident G D b (by omega)
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil K (List.length_pos_iff.mp touch)
  obtain ⟨hyC,hby⟩ := List.mem_filter.mp hy
  obtain ⟨i,_,hiy⟩ := List.mem_map.mp hyC
  let A := b::(remainingCenters i).map C.vertex
  have fill := C.fill_with_blue G hc.2.1 (Or.inl len) i (hiy ▸ hby)
  have hlen : A.length=2 := by simp [A,remainingCenters,len]
  have fresh (u) (hu : u ∈ A) : u ∉ D := by
    obtain eq | hm := List.mem_cons.mp hu
    · exact eq ▸ cfresh
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
      exact fresh_white G D _ (hc.1 (C.index_mem j))
  have cn (u) (hu : u ∈ C.nodes) : localCredit .four G D A u = 149 := by
    have hz := covered_block_red G D A C.nodes ((Piece.cycle C).closed hc) fill hu
    simp only [localCredit,hz,isolateRate,hc.2.2 u hu]
    rfl
  have exCredit (u) (hu : u ∈ E) :
      81 ≤ localCredit .four G D A u ∧ (whiteDegree G W u=1 → 98 ≤ localCredit .four G D A u) := by
    have huN := inN u hu
    have hp := positive u huN
    have hd := bnd u huN
    have after := residual_degree_le G D A u
    change whiteDegree G (white G (A++D)) u ≤ whiteDegree G W u at after
    have cap (k) (hk : whiteDegree G (white G (A++D)) u ≤ k) := Row.four.blue_mono hk
    have h2 := cap 2 (by omega)
    change _ ≤ 68 at h2
    change whiteDegree G (white G D) u≠0 at hp
    have hrate : isolateRate .four G D u=8 := by simp only [isolateRate,hp,↓reduceIte]; rfl
    simp only [localCredit,hrate]
    change 81 ≤ 133-_+(4-whiteDegree G W u)*8 ∧ (_ → 98 ≤ 133-_+(4-whiteDegree G W u)*8)
    constructor
    · omega
    · intro h
      have h1 := cap 1 (by omega)
      change _ ≤ 59 at h1
      omega
  have cost : potential Row.four.params G (A++D) + 4*149 + sumOver E (localCredit .four G D A) + 76 ≤
      potential Row.four.params G D+24 := by
    let S := C.nodes++E
    have sn : S.Nodup := List.nodup_append.mpr ⟨C.nodup,en,fun x hx y hy eq => out y hy (eq ▸ hx)⟩
    have succ (x) (hx : x ∈ E) : x ∈ newlyCovered G D A := by
      have hh := List.mem_filter.mp (inN x hx)
      exact batch_companion G D A x hh.1 ((covers_iff _ _ _).mpr (Or.inr ⟨b,by simp [A],hh.2⟩))
    have hd := s.square_drop A S b hb deg (by simp [A]) sn (by
      intro x hx
      obtain hh | hh := List.mem_append.mp hx
      · exact batch_companion G D A x (hc.1 hh) (fill x hh)
      · exact succ x hh) (by
      intro x hx
      obtain hh | hh := List.mem_append.mp hx
      · rw [hc.2.2 x hh]; decide
      · exact positive x (inN x hh))
    rw [show sumOver S _ = _ from sumOver_append C.nodes E (localCredit .four G D A),
        sumOver_congr C.nodes cn,sumOver_const,C.length_nodes,len] at hd
    omega
  have twoOrThree : 2 ≤ K.length := by
    by_cases h : 2 ≤ K.length
    · exact h
    · have hEl : E.length=2 := by change 0<K.length at touch; omega
      have he := sumOver_le E (f := fun _ => 81) (g := localCredit .four G D A) (fun u hu => (exCredit u hu).1)
      rw [sumOver_const,hEl] at he
      exact False.elim (s.stuck _ (good_support .four G D A s.distinct (by simp [A]) fresh (by
        rw [hlen]; change _ + 369*2 ≤ _; omega)))
  have lessThree : K.length < 3 := by
    by_cases h : K.length < 3
    · exact h
    · have k3 : K.length=3 := by omega
      let S := K
      have sub (x) (hx : x ∈ K) : x ∈ newlyCovered G D [b] := by
        obtain ⟨hc',ha⟩ := List.mem_filter.mp hx
        exact batch_companion G D [b] x (hc.1 hc') ((covers_one G _ _).mpr (Or.inr ha))
      have hd := s.square_drop [b] K b hb deg (by simp) kn sub (by
        intro x hx; rw [hc.2.2 x (List.mem_filter.mp hx).1]; decide)
      let R := C.nodes.filter fun x => !(G.adj b x)
      have hr : R.length=1 := by
        have hh := complementary_length C.nodes (G.adj b)
        change K.length+R.length=C.nodes.length at hh
        rw [C.length_nodes,len] at hh
        omega
      obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil R (List.length_pos_iff.mp (by omega))
      have only (x) (hx : x ∈ K) : ((white G ([b]++D)).filter (G.adj x)) ⊆ [z] := by
        intro u hu
        obtain ⟨huW,hxu⟩ := List.mem_filter.mp hu
        have huC := ((Piece.cycle C).closed hc).2 x (List.mem_filter.mp hx).1 u ((white_sublist G [b] D).subset huW) hxu
        have hno := (mem_white G ([b]++D) u).mp huW
        rw [covers_append] at hno
        have hbu : G.adj b u=false := by simp [covers] at hno; exact hno.1.2
        have hR : u ∈ R := List.mem_filter.mpr ⟨huC,by simp [hbu]⟩
        exact List.mem_singleton.mpr (one_only R (by omega) hz hR)
      have wh (x) (hx : x ∈ K) :
          149 ≤ localCredit .four G D [b] x + (if G.adj z x then 59 else 0) := by
        have hh := hc.2.2 x (List.mem_filter.mp hx).1
        have low : whiteDegree G (white G ([b]++D)) x ≤ 1 :=
          (List.filter_sublist.nodup (white_nodup G ([b]++D))).length_le_of_subset (only x hx)
        have hw := Row.four.blue_mono low
        change _ ≤ 59 at hw
        simp only [localCredit,isolateRate,hh]
        cases ha : G.adj z x with
        | true => change 149 ≤ 133-_+2*8+59; omega
        | false =>
          have he : whiteDegree G (white G ([b]++D)) x=0 := by
            apply List.length_eq_zero_iff.mpr
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro u hu
            have eq := List.mem_singleton.mp (only x hx hu)
            have hadj := (List.mem_filter.mp hu).2
            rw [eq,G.symm x z,ha] at hadj
            contradiction
          rw [he]; decide +revert
      have hl := sumOver_le K wh
      rw [sumOver_const,k3,sumOver_add,sumOver_indicator] at hl
      have zd := s.white_cap z (hc.1 (List.mem_filter.mp hz).1)
      have ksub : K ⊆ white G D := fun _ h => hc.1 (List.mem_filter.mp h).1
      have db := (List.filter_sublist.nodup kn).length_le_of_subset (List.filter_subset (G.adj z) ksub)
      change _ ≤ whiteDegree G (white G D) z at db
      exact False.elim (s.stuck _ (good_support .four G D [b] s.distinct (by simp)
        (by simpa using cfresh) (by change _+369 ≤ _; omega)))
  have k2 : K.length=2 := by omega
  refine ⟨k2,?_⟩
  intro u hu hout
  have um : u ∈ E := List.mem_filter.mpr ⟨hu,decide_eq_true hout⟩
  have el : E.length=1 := by omega
  by_cases two : whiteDegree G W u=2
  · exact two
  have pos := positive u hu
  have cap := bnd u hu
  have low := (exCredit u um).2 (by omega)
  have one := sumOver_subset [u] E (by simp) en (by simpa using um) (localCredit .four G D A)
  simp only [sumOver_cons,sumOver_nil,Nat.add_zero] at one
  exact False.elim (s.stuck _ (good_support .four G D A s.distinct (by simp [A]) fresh (by
    rw [hlen]; change _+369*2 ≤ _; omega)))

end Terminal
end Domination
