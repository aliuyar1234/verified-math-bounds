import Domination.RegularOrdinary

namespace Domination

theorem sumOver_partition (l : List α) (p : α → Bool) (f : α → Nat) :
    sumOver l f = sumOver (l.filter p) f + sumOver (l.filter (fun v => !p v)) f := by
  rw [sumOver_filter,sumOver_filter,← sumOver_add]
  apply sumOver_congr
  intro x _
  cases h : p x <;> simp

theorem sumOver_subset [DecidableEq α] (l s : List α) (hl : l.Nodup) (hs : s.Nodup)
    (sub : l ⊆ s) (f : α → Nat) : sumOver l f ≤ sumOver s f := by
  let val (a b : α) := if b=a then f a else 0
  have he (a) (ha : a ∈ l) : f a = sumOver s (val a) := (single_sum s hs a (sub ha) _).symm
  rw [sumOver_congr l he,sumOver_swap]
  apply sumOver_le
  intro b _
  by_cases hb : b ∈ l
  · have eq : sumOver l (val · b) = sumOver l (fun a => if a=b then f b else 0) := by
      apply sumOver_congr
      intro a _
      by_cases ha : a=b <;> simp [val,ha,Ne.symm]
    rw [eq,single_sum l hl b hb]
    exact Nat.le_refl _
  · have z := sumOver_congr (f := (val · b)) (g := fun _ => 0) l (by
      intro a ha
      have ne : b ≠ a := by intro he; exact hb (he ▸ ha)
      simp [val,ne])
    rw [z,sumOver_const,Nat.zero_mul]
    omega

namespace RegularBlock

variable {G : SimpleGraph n} {D H : List (Fin n)} {k : Nat}

def firstLayer (G : SimpleGraph n) (H : List (Fin n)) (v : Fin n) := H.filter (G.adj v)
def secondLayer (G : SimpleGraph n) (H : List (Fin n)) (v : Fin n) := H.filter fun u => !(covers G [v] u)

theorem second_length (h : RegularBlock G D H k) {v : Fin n} (hv : v ∈ H) :
    (secondLayer G H v).length = H.length-k-1 := by
  have he := complementary_length H (covers G [v])
  rw [h.closed_degree hv] at he
  unfold secondLayer
  omega

theorem layer_partition (h : RegularBlock G D H k) {v : Fin n} (hv : v ∈ H) (f : Fin n → Nat) :
    sumOver H f = f v + sumOver (firstLayer G H v) f + sumOver (secondLayer G H v) f := by
  rw [sumOver_partition H (covers G [v]) f]
  congr 1
  unfold firstLayer
  rw [sumOver_filter,sumOver_filter]
  have hs : f v = sumOver H (fun x => if x=v then f v else 0) := (single_sum H h.nodup v hv _).symm
  rw [hs,← sumOver_add]
  apply sumOver_congr
  intro x _
  by_cases he : x=v
  · subst x
    simp [covers,G.loopless]
  · simp [covers,he,Ne.symm he]

theorem layer_degrees (h : RegularBlock G D H k) {v x : Fin n} (hv : v ∈ H) (hx : x ∈ H) :
    (if G.adj x v then 1 else 0) + whiteDegree G (firstLayer G H v) x +
      whiteDegree G (secondLayer G H v) x = k := by
  have he := h.layer_partition hv (fun u => if G.adj x u then 1 else 0)
  rw [sumOver_indicator,sumOver_indicator,sumOver_indicator,h.internal_degree hx] at he
  simp only [Nat.mul_one] at he
  exact he.symm

theorem first_to_second (h : RegularBlock G D H k) {v x : Fin n} (hv : v ∈ H)
    (hx : x ∈ firstLayer G H v) : whiteDegree G (secondLayer G H v) x = k-1 := by
  obtain ⟨hxH,hvx⟩ := List.mem_filter.mp hx
  have he := h.layer_degrees hv hxH
  have hxv := (G.symm x v).trans hvx
  have hz : whiteDegree G (firstLayer G H v) x = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    obtain ⟨hyH,hvy⟩ := List.mem_filter.mp hy
    rw [h.triangleFree v hv x hxH y hyH hvx hvy]
    decide
  simp only [hxv,↓reduceIte,hz,Nat.add_zero] at he
  omega

theorem edge_sum (G : SimpleGraph n) (l s : List (Fin n)) :
    sumOver l (whiteDegree G s) = sumOver s (whiteDegree G l) := by
  let val (x y : Fin n) := if G.adj x y then 1 else 0
  have eq (s : List (Fin n)) (x : Fin n) : whiteDegree G s x = sumOver s (val x) := by
    simp [val,whiteDegree,sumOver_indicator]
  rw [sumOver_congr l (fun x _ => eq s x),sumOver_swap]
  apply sumOver_congr
  intro y _
  rw [eq]
  apply sumOver_congr
  intro x _
  simp only [val,G.symm x y]

theorem common_total (h : RegularBlock G D H k) {v : Fin n} (hv : v ∈ H) :
    sumOver (secondLayer G H v) (whiteDegree G (firstLayer G H v)) = (k-1)*k := by
  rw [edge_sum, sumOver_congr _ (fun x hx => h.first_to_second hv hx),sumOver_const,firstLayer,h.internal_degree hv]

theorem second_nonadj {x v : Fin n} (hx : x ∈ secondLayer G H v) :
    x ∈ H ∧ v ≠ x ∧ G.adj v x = false := by
  obtain ⟨hx,hh⟩ := List.mem_filter.mp hx
  simpa [covers] using And.intro hx hh

theorem common_positive (h : RegularBlock G D H k) {v x : Fin n} (hv : v ∈ H)
    (hx : x ∈ secondLayer G H v) : 0 < whiteDegree G (firstLayer G H v) x := by
  obtain ⟨hxH,hn,ha⟩ := second_nonadj hx
  obtain ⟨c,hc,hcv,hcx⟩ := h.diameter v hv x hxH
  obtain he | hcv := (covers_one G c v).mp hcv
  · subst c
    simp [covers,hn,ha] at hcx
  obtain he | hcx := (covers_one G c x).mp hcx
  · subst c
    simp [G.symm x v,ha] at hcv
  have hm : c ∈ (firstLayer G H v).filter (G.adj x) :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hc,(G.symm v c).trans hcv⟩,(G.symm x c).trans hcx⟩
  exact List.length_pos_iff.mpr (fun he => by rw [he] at hm; contradiction)

theorem singleton_common_of_sparse (h : RegularBlock G D H k) {v : Fin n} (hv : v ∈ H)
    (sparse : (k-1)*k < 2*(H.length-k-1)) :
    ∃ x ∈ secondLayer G H v, whiteDegree G (firstLayer G H v) x = 1 := by
  apply Classical.byContradiction
  intro hn
  have low := sumOver_le (secondLayer G H v) (f := fun _ => 2) (g := whiteDegree G (firstLayer G H v)) (by
    intro x hx
    have hh := h.common_positive hv hx
    by_cases he : whiteDegree G (firstLayer G H v) x = 1
    · exact False.elim (hn ⟨x,hx,he⟩)
    · omega)
  rw [sumOver_const,h.second_length hv,h.common_total hv] at low
  omega

theorem pair_footprint (h : RegularBlock G D H k) {v x : Fin n} (hv : v ∈ H)
    (hx : x ∈ secondLayer G H v) :
    (H.filter (covers G [v,x])).length + whiteDegree G (firstLayer G H v) x = 2*(k+1) := by
  obtain ⟨hxH,hne,hvx⟩ := second_nonadj hx
  have he := indicator_union H (covers G [v]) (covers G [x])
  rw [h.closed_degree hv,h.closed_degree hxH] at he
  have hun : covers G [v,x] = fun u => covers G [v] u || covers G [x] u := by
    funext u
    exact covers_append G [v] [x] u
  have hi : H.filter (fun u => covers G [v] u && covers G [x] u) = (firstLayer G H v).filter (G.adj x) := by
    unfold firstLayer
    rw [List.filter_filter]
    apply List.filter_congr
    intro u _
    by_cases huv : u=v
    · subst u
      simp [covers,Ne.symm hne,(G.symm x v).trans hvx,G.loopless]
    · by_cases hux : u=x
      · subst u
        simp [covers,hne,hvx,G.loopless]
      · simp [covers,beq_eq_false_iff_ne.mpr (Ne.symm huv),beq_eq_false_iff_ne.mpr (Ne.symm hux),Bool.and_comm]
  rw [← hun,hi] at he
  unfold whiteDegree
  omega

end RegularBlock
end Domination
