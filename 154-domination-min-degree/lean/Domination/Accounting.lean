import Domination.Certificates
import Domination.Sums

namespace Domination

theorem Row.blue_zero (r : Row) : r.params.b 0 = 0 := by cases r <;> rfl

theorem Row.blue_mono (r : Row) {i j : Nat} (h : i ≤ j) :
    r.params.b i ≤ r.params.b j := by
  have bounded (s : Row) : ∀ a b : Fin 7, a.val ≤ b.val → s.params.b a.val ≤ s.params.b b.val := by
    cases s <;> decide +kernel
  have cap (s : Row) (k : Nat) : s.params.b (min k 6) = s.params.b k := by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => cases s <;> rfl
    | k+6 => rw [Nat.min_eq_right (by omega)]; cases s <;> rfl
  rw [← cap r i, ← cap r j]
  exact bounded r ⟨_,by omega⟩ ⟨_,by omega⟩ (by change min i 6 ≤ min j 6; omega)

theorem Row.blue_cap (r : Row) (j : Nat) : r.params.b j ≤ r.params.b r.params.d := by
  cases r <;> simp only [Row.params] <;> split <;> decide

theorem Row.blue_le_white (r : Row) (j : Nat) : r.params.b j ≤ r.params.w := by
  apply Nat.le_trans (r.blue_cap j)
  cases r <;> decide

theorem Row.incidence_rate (r : Row) {cap j lost : Nat} (hcap : cap ≤ r.params.d)
    (hj : j ≤ cap) (hl : lost ≤ j) :
    r.params.b (j-lost) + lost*r.params.rate cap ≤ r.params.b j := by
  have check (c : Row) : ∀ i j l : Fin (c.params.d+1), j.val ≤ i.val → l.val ≤ j.val →
      c.params.b (j.val-l.val) + l.val*c.params.rate i.val ≤ c.params.b j.val := by
    cases c <;> decide +kernel
  exact check r ⟨cap,by omega⟩ ⟨j,by omega⟩ ⟨lost,by omega⟩ hj hl

@[simp] theorem covers_append (G : SimpleGraph n) (A D : List (Fin n)) (v : Fin n) :
    covers G (A++D) v = (covers G A v || covers G D v) := by simp [covers]

theorem white_append (G : SimpleGraph n) (A D : List (Fin n)) :
    white G (A++D) = (white G D).filter (fun v => !(covers G A v)) := by
  simp [white, List.filter_filter]

theorem white_sublist (G : SimpleGraph n) (A D : List (Fin n)) :
    (white G (A++D)).Sublist (white G D) := white_append G A D ▸ List.filter_sublist

theorem weight_mono (r : Row) (G : SimpleGraph n) {W W' : List (Fin n)}
    (hw : W'.Sublist W) (v : Fin n) : weight r.params G W' v ≤ weight r.params G W v := by
  by_cases hv : v ∈ W'
  · simp [weight, hv, hw.subset hv]
  · have hb := r.blue_le_white (whiteDegree G W' v)
    have hm := r.blue_mono ((hw.filter (G.adj v)).length_le)
    by_cases h : v ∈ W <;> simp_all [weight, whiteDegree]

def loss (r : Row) (G : SimpleGraph n) (D A : List (Fin n)) (v : Fin n) :=
  weight r.params G (white G D) v - weight r.params G (white G (A++D)) v

theorem exact_potential_drop (r : Row) (G : SimpleGraph n) (D A : List (Fin n)) :
    potential r.params G (A++D) + sumOver (List.finRange n) (loss r G D A) =
      potential r.params G D := by
  change sumOver _ _ + sumOver _ _ = sumOver _ _
  rw [← sumOver_add]
  apply sumOver_congr
  intro v _
  have := weight_mono r G (white_sublist G A D) v
  unfold loss
  omega

theorem selected_degree_zero (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n) (hv : v ∈ D) :
    whiteDegree G (white G D) v = 0 := by
  unfold whiteDegree
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro u hu hadj
  have h := (covers_iff G D u).mpr (Or.inr ⟨v,hv,hadj⟩)
  have := (mem_white G D u).mp hu
  simp_all

theorem selected_weight_zero (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n)
    (hv : v ∈ D) : weight r.params G (white G D) v = 0 := by
  have h := (covers_iff G D v).mpr (Or.inl hv)
  simp [weight, h, selected_degree_zero G D v hv, r.blue_zero]

theorem sumOver_indicator (l : List α) (p : α → Bool) (a : Nat) :
    sumOver l (fun x => if p x then a else 0) = (l.filter p).length * a := by
  rw [← sumOver_filter, sumOver_const, Nat.mul_comm]

theorem filter_single (l : List α) [DecidableEq α] (hl : l.Nodup) (v : α) (hv : v ∈ l) :
    (l.filter (fun x => decide (x=v))).length = 1 := by
  induction l with
  | nil => simp at hv
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    by_cases he : x=v
    · subst v
      have hh : xs.filter (fun y => decide (y=x)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        exact fun h => hx (h ▸ hy)
      simp [hh]
    · have hmem : v ∈ xs := by simpa [Ne.symm he] using hv
      simp [he, ih hxs hmem]

/-- Selecting a white vertex earns its full weight and at least the
    white-to-blue difference on each of its original white neighbors. -/
theorem singleton_white_drop (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (v : Fin n)
    (hv : v ∈ white G D) :
    potential r.params G ([v]++D) + r.params.w +
        whiteDegree G (white G D) v * (r.params.w - r.params.b r.params.d) ≤
      potential r.params G D := by
  let V := List.finRange n
  let gain := r.params.w - r.params.b r.params.d
  let self (u : Fin n) := if u=v then r.params.w else 0
  let edge (u : Fin n) := if G.adj v u && !(covers G D u) then gain else 0
  have hs : sumOver V self = r.params.w := by
    simpa [V,self,sumOver_indicator, filter_single _ (List.nodup_finRange n) v (by simp)] using
      sumOver_indicator V (fun u => decide (u = v)) r.params.w
  have he : sumOver V edge = whiteDegree G (white G D) v * gain := by
    unfold edge whiteDegree white V
    rw [sumOver_indicator, List.filter_filter]
  have hb : ∀ u ∈ V, self u+edge u ≤ loss r G D [v] u := by
    intro u _
    by_cases huv : u=v
    · subst u
      have hz := selected_weight_zero r G ([v]++D) v (by simp)
      unfold loss
      rw [hz]
      simp [weight, hv, self, edge, G.loopless]
    · by_cases hadj : G.adj v u = true ∧ covers G D u = false
      · have init := (mem_white G D u).mpr hadj.2
        have cov := (covers_iff G ([v]++D) u).mpr (Or.inr ⟨v, by simp, hadj.1⟩)
        have cap := r.blue_cap (whiteDegree G (white G ([v]++D)) u)
        have notmem : u ∉ white G ([v]++D) := by rw [mem_white, cov]; decide
        simp only [self,huv,↓reduceIte,Nat.zero_add,edge,hadj.1,hadj.2,Bool.not_false,
          Bool.and_self,loss,weight,init,notmem,gain]
        omega
      · simp [self,huv,edge,hadj]
  have h := sumOver_le V hb
  rw [sumOver_add, hs, he] at h
  have hd := exact_potential_drop r G D [v]
  change potential r.params G ([v]++D) + sumOver V (loss r G D [v]) = _ at hd
  unfold gain at h
  omega

theorem large_white_good (r : Row) (G : SimpleGraph n) (D : List (Fin n)) (hD : D.Nodup)
    (v : Fin n) (hv : v ∈ white G D) (hk : r.params.d+1 ≤ whiteDegree G (white G D) v) :
    GoodMove r.params G D [v] := by
  have hm := singleton_white_drop r G D v hv
  have hs := (head_certificates r).1
  have hn : v ∉ D := by
    intro h
    have := (covers_iff G D v).mpr (Or.inl h)
    have := (mem_white G D v).mp hv
    simp_all
  refine ⟨by simp, by simpa using List.nodup_cons.mpr ⟨hn,hD⟩, ?_⟩
  have hmul := Nat.mul_le_mul_right (r.params.w-r.params.b r.params.d) hk
  rw [Nat.mul_sub] at hmul
  have hwb := r.blue_le_white r.params.d
  have hle := Nat.mul_le_mul_left (r.params.d+1) hwb
  have hd : (r.params.d+2)*r.params.w = (r.params.d+1)*r.params.w + r.params.w :=
    Nat.succ_mul _ _
  simp only [List.length_singleton, Nat.mul_one]
  omega

end Domination
