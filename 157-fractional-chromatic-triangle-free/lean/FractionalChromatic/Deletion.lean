import FractionalChromatic.Graph

namespace FractionalChromatic.Deletion

/-- A bounded rational potential cannot improve by a fixed positive amount forever. -/
theorem bounded_ascent {X : Type} (φ : X → Rat) (ok : X → Prop) (U δ : Rat)
    (bound : ∀ x, ok x → φ x ≤ U) (positive : 0 < δ)
    (next : ∀ x, ok x → ∃ y, ok y ∧ φ x + δ ≤ φ y) : ∀ x, ¬ok x := by
  intro x hx
  have iter (j : Nat) : ∃ y, ok y ∧ φ x + (j : Rat)*δ ≤ φ y := by
    induction j with
    | zero => exact ⟨x, hx, by grind⟩
    | succ j ih =>
      obtain ⟨y, hy, hv⟩ := ih
      obtain ⟨z, hz, hs⟩ := next y hy
      exact ⟨z, hz, by rw [Rat.natCast_add]; grind⟩
  let r := (U - φ x) / δ
  let j := r.floor.toNat + 1
  have hfloor : r.floor < (j : Int) := by unfold j; omega
  have hj : r < (j : Rat) := Rat.floor_lt_iff.mp hfloor
  have lim := (Rat.div_lt_iff positive).mp hj
  obtain ⟨y, hy, hv⟩ := iter j
  have := bound y hy
  grind

private theorem increase (b y e gap δ M v : Rat)
    (he : 0 ≤ e) (h₁ : b + e*v ≤ y + e*e*M) (h₂ : e*gap ≤ e*v)
    (h₃ : e*(e*(2*(M+1))) ≤ e*gap) (h₄ : δ*2 = e*gap) : b + δ ≤ y := by
  have sq := Rat.mul_nonneg he he
  grind

/-- If every deletion fails to pay the integer threshold, a uniform quadratic
    error and positive first-order gain force a contradiction on that support. -/
theorem deletion_induction {X : Type} (G : SimpleGraph n) (w : Fin n → Nat)
    (live : X → List (Fin n)) (φ : X → Rat) (U M cap : Rat)
    (hM : 0 ≤ M) (hcap : 0 < cap) (bounded : ∀ x, φ x ≤ U)
    (empty : ∀ x, live x = [] → φ x ≤ 0)
    (step : ∀ x (t : Int), (t : Rat) < φ x → live x ≠ [] →
      (∃ (z : Fin n) (y : X), z ∈ live x ∧ (live y).length < (live x).length ∧
        (∀ v ∈ live y, v ∈ live x ∧ v ≠ z ∧ G.adj z v = false) ∧
        (t : Rat) < (w z : Rat) + φ y) ∨
      (∀ e : Rat, 0 < e → e ≤ cap → ∃ y, live y = live x ∧
        φ x + e*(φ x-t) ≤ φ y + e*e*M)) (x : X) :
    ∃ I : List (Fin n), I.Nodup ∧ IsIndep G I ∧ I ⊆ live x ∧ φ x ≤ (weightSum w I : Rat) := by
  suffices claim : ∀ (a : X) (t : Int), (t : Rat) < φ a →
      ∃ I, I.Nodup ∧ IsIndep G I ∧ I ⊆ live a ∧ t < (weightSum w I : Int) by
    have hl := Rat.ceil_lt (x := φ x)
    have ht : (((φ x).ceil - 1 : Int) : Rat) < φ x := by rw [Rat.intCast_sub]; grind
    obtain ⟨I, hn, hi, hs, hw⟩ := claim x _ ht
    exact ⟨I, hn, hi, hs, Rat.ceil_le_iff.mp (by omega : (φ x).ceil ≤ (weightSum w I : Int))⟩
  intro a
  induction hs : (live a).length using Nat.strongRecOn generalizing a with
  | ind s ih =>
    intro t ht
    by_cases hneg : t < 0
    · exact ⟨[], by simp, fun _ h => by simp at h, List.nil_subset _, by simpa [weightSum]⟩
    apply Classical.byContradiction
    intro noSet
    let gap := φ a - (t : Rat)
    let e := min cap (gap/(2*(M+1)))
    have hg : 0 < gap := by unfold gap; grind
    have hm : 0 < 2*(M+1) := by grind
    have ediv := Rat.div_mul_cancel (a := gap) (Rat.ne_of_gt hm)
    have epos : 0 < e := by
      have hp := (Rat.lt_div_iff hm).mpr (show 0*(2*(M+1)) < gap by grind)
      unfold e; grind
    have ec : e ≤ cap := by unfold e; grind
    have ez : e * (2*(M+1)) ≤ gap := by
      have hel : e ≤ gap/(2*(M+1)) := by unfold e; grind
      have := Rat.mul_le_mul_of_nonneg_right hel (Rat.le_of_lt hm)
      grind
    let δ := e*gap/2
    have hδeq := Rat.div_mul_cancel (a := e*gap) (show (2 : Rat) ≠ 0 by decide +kernel)
    have hδ : 0 < δ := by
      have hp := Rat.mul_pos epos hg
      unfold δ; grind
    let ok (b : X) := live b = live a ∧ φ a ≤ φ b
    apply bounded_ascent φ ok U δ (fun y _ => bounded y) hδ _ a ⟨rfl, Rat.le_refl⟩
    intro b hb
    obtain ⟨hl, hv⟩ := hb
    have hbpos : (t : Rat) < φ b := by grind
    have hne : live b ≠ [] := by
      intro emp
      have he := empty b emp
      have := Rat.intCast_nonneg.mpr (show 0 ≤ t by omega)
      grind
    rcases step b t hbpos hne with ⟨z,y,hz,hy,hsub,hpay⟩ | advance
    · have hsmall : (live y).length < s := by simpa [hl, hs] using hy
      have hsubt : ((t-(w z : Int) : Int) : Rat) < φ y := by
        rw [Rat.intCast_sub, Rat.intCast_natCast]; grind
      obtain ⟨I, hn, hi, hsI, hw⟩ := ih _ hsmall y rfl _ hsubt
      exfalso
      apply noSet
      refine ⟨z :: I, List.nodup_cons.mpr ⟨fun h => (hsub z (hsI h)).2.1 rfl, hn⟩, ?_, ?_, ?_⟩
      · intro u hu v hv'
        rcases List.mem_cons.mp hu with eu | inu
        · subst u
          rcases List.mem_cons.mp hv' with ev | inv
          · subst v; exact G.loopless _
          · exact (hsub _ (hsI inv)).2.2
        · rcases List.mem_cons.mp hv' with ev | inv
          · subst v; rw [G.symm]; exact (hsub _ (hsI inu)).2.2
          · exact hi _ inu _ inv
      · rw [← hl]; intro v h
        rcases List.mem_cons.mp h with rfl | hv
        · exact hz
        · exact (hsub _ (hsI hv)).1
      · rw [weightSum_eq_sum, List.map_cons, List.sum_cons, ← weightSum_eq_sum]; omega
    · obtain ⟨y, hyl, hy⟩ := advance e epos ec
      have hgap : gap ≤ φ b - (t : Rat) := by unfold gap; grind
      have he₁ := Rat.mul_le_mul_of_nonneg_left hgap (Rat.le_of_lt epos)
      have he₂ := Rat.mul_le_mul_of_nonneg_left ez (Rat.le_of_lt epos)
      have grow := increase (φ b) (φ y) e gap δ M (φ b-t) (Rat.le_of_lt epos) hy he₁ he₂ hδeq
      exact ⟨y, ⟨hyl.trans hl, by grind⟩, grow⟩

/-- A relative multiplicative update changes a rational kernel term by its
    linear part with a uniform lower error even near zero coordinates. -/
theorem ratio_step {H e u v d : Rat} (hH : 0 ≤ H) (hH' : H ≤ 1) (he : 0 ≤ e)
    (hu : 0 ≤ u) (hu' : u ≤ d) (hv : 0 ≤ v) (hv' : v ≤ d) :
    H + e*H*(u-v) - e^2*d^2 ≤ H*(1+e*u)/(1+e*v) := by
  have ev := Rat.mul_nonneg he hv
  have pos : 0 < 1+e*v := by grind
  have div := Rat.div_mul_cancel (a := H*(1+e*u)) (Rat.ne_of_gt pos)
  have Huv := Rat.mul_le_mul_of_nonneg_right hH' hu
  have mulv := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (show H*u ≤ u by grind) hu') hv
  have dv := Rat.mul_le_mul_of_nonneg_left hv' (Rat.le_trans hu hu')
  have Hvv := Rat.mul_nonneg (Rat.mul_nonneg hH hv) hv
  have ds := Rat.mul_nonneg (Rat.le_trans hu hu') (Rat.le_trans hu hu')
  have hs : H*(u-v)*v ≤ d*d := by grind
  have e2 := Rat.mul_nonneg he he
  have err := Rat.mul_le_mul_of_nonneg_left hs e2
  have tail := Rat.mul_nonneg (Rat.mul_nonneg e2 ds) ev
  apply Rat.le_of_mul_le_mul_right (c := 1+e*v) _ pos
  grind

end FractionalChromatic.Deletion
