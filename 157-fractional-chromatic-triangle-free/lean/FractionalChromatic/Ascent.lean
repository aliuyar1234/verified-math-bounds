import FractionalChromatic.Normalize
import FractionalChromatic.MonomialMove

namespace FractionalChromatic
open TwoHop Kernel Paths

def totalWeight (w : Fin n → Nat) := vsum (fun i => (w i : Rat))

theorem totalWeight_eq (w : Fin n → Nat) : totalWeight w = (weightSum w (List.finRange n) : Rat) := by
  rw [weightSum_eq_sum]
  suffices ∀ l : List (Fin n), sumL l (fun i => (w i : Rat)) = ((l.map w).sum : Nat) by exact this _
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

private theorem root_move (G : SimpleGraph n) {d N : Nat} (hN : 0 < N) (hd : 1 ≤ d)
    (reg : ∀ i, degree G i = d) {a : Aux n} (cube : InCube a) {e : Rat} (he : 0 ≤ e)
    (v : Fin n) : rootValue G d N a v + e*rootDrift G d N a v - e^2*(d : Rat)^2 ≤
      rootValue G d N (move G d a e) v := by
  have H := demand_move G hN reg cube he v
  have P := sumL_le (walks G v) (fun p _ => Q_move G d hd reg cube he 24 [v,p.1,p.1,p.2] (by simp))
  rw [sumL_add, sumL_mul] at P
  change pathP G d v (M a) + e*pathP G d v (mDrift G d a) ≤ pathP G d v (M (move G d a e)) at P
  have c := D_nonneg (N := N) (x := (d : Rat)) (r := 1) hN (by decide +kernel)
    (Rat.natCast_le_natCast.mpr hd)
  have pay := Rat.mul_le_mul_of_nonneg_left P c
  unfold rootValue rootDrift; grind only

theorem Φ_move (G : SimpleGraph n) {d N : Nat} (hN : 0 < N) (hd : 1 ≤ d)
    (reg : ∀ i, degree G i = d) (w : Fin n → Nat) {a : Aux n} (cube : InCube a)
    {e : Rat} (he : 0 ≤ e) :
    Φ G d N w a + e*Φdrift G d N w a ≤ Φ G d N w (move G d a e) + e*e*((d : Rat)^2*totalWeight w) := by
  let k := e^2*(d : Rat)^2
  have each (i : Fin n) := Rat.mul_le_mul_of_nonneg_left (root_move G hN hd reg cube he i)
    (Rat.natCast_nonneg (a := w i))
  have hs := sumL_le (List.finRange n) (fun i _ => each i)
  have eqn : (fun i => (w i : Rat)*(rootValue G d N a i+e*rootDrift G d N a i-k)) =
      (fun i => ((w i : Rat)*rootValue G d N a i+e*((w i : Rat)*rootDrift G d N a i))+(-k)*(w i : Rat)) := by
    funext; grind only
  change sumL _ (fun i => (w i : Rat)*(rootValue G d N a i+e*rootDrift G d N a i-k)) ≤ _ at hs
  rw [eqn, sumL_add, sumL_add, sumL_mul, sumL_mul] at hs
  change Φ G d N w a + e*Φdrift G d N w a + (-k)*totalWeight w ≤ Φ G d N w (move G d a e) at hs
  unfold k at hs; grind only

/-- All auxiliary coordinates are in the cube. Every nonempty support has a coordinate at one. -/
private abbrev State (n : Nat) := {a : Aux n // InCube a ∧
  ((∀ i, a i = 0) ∨ ∃ i, a i = 1)}

private def state (a : Aux n) (ha : InCube a) : State n :=
  ⟨normalized a, (normalized_spec a ha).1, (normalized_spec a ha).2.2.2⟩

private theorem erased_cube (G : SimpleGraph n) (a : Aux n) (cube : InCube a) (z : Fin n) :
    InCube (eraseClosed G a z) := by
  intro i; unfold eraseClosed; split
  · exact ⟨Rat.le_refl, by decide +kernel⟩
  · exact cube i

private theorem support_after (G : SimpleGraph n) (a : Aux n) (z : Fin n)
    (hz : z ∈ support a) :
    (support (eraseClosed G a z)).length < (support a).length ∧
    ∀ v ∈ support (eraseClosed G a z), v ∈ support a ∧ v ≠ z ∧ G.adj z v = false := by
  have sub (v : Fin n) (hv : v ∈ support (eraseClosed G a z)) :
      v ∈ support a ∧ v ≠ z ∧ G.adj z v = false := by
    simp only [mem_support, eraseClosed] at hv
    split at hv
    · exact (Rat.lt_irrefl hv).elim
    · next no =>
      have e : closed G z v = false := Bool.eq_false_iff.mpr no
      simp only [closed, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at e
      exact ⟨(mem_support a v).mpr hv, Ne.symm e.1, e.2⟩
  have H : support (eraseClosed G a z) ⊆ (support a).erase z := by
    intro v hv
    have ⟨ha,ne,_⟩ := sub v hv; exact (List.mem_erase_of_ne ne).mpr ha
  have nodup : (support (eraseClosed G a z)).Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  have len := nodup.length_le_of_subset H
  have er := List.length_erase_of_mem hz
  have nz := List.length_pos_of_mem hz
  exact ⟨by omega, sub⟩

private theorem total_mass (x : State n) (nonempty : support x.val ≠ []) : 1 ≤ vsum x.val := by
  obtain zero | ⟨i,hi⟩ := x.property.2
  · exfalso; apply nonempty
    apply List.eq_nil_iff_forall_not_mem.mpr; intro v hv
    have pos := (mem_support _ _).mp hv; rw [zero] at pos; exact Rat.lt_irrefl pos
  · have cmp := sumL_le (List.finRange n)
      (f := fun z => if z = i then x.val z else 0) (g := x.val)
      (fun z _ => by split <;> first | exact Rat.le_refl | exact (x.property.1 _).1)
    change vsum _ ≤ vsum _ at cmp
    rwa [vsum_single,hi] at cmp

theorem regular_weighted_start (G : SimpleGraph n) {d N : Nat} (hd : 4 ≤ d) (hN : 0 < N)
    (reg : ∀ i, degree G i = d) (ht : TriangleFree G) (w : Fin n → Nat) :
    ∃ I, I.Nodup ∧ IsIndep G I ∧
      (g N d+((d : Rat)*(d-1)*Moment.root d)*D N d 1)*totalWeight w ≤ (weightSum w I : Rat) := by
  let live (x : State n) := support x.val
  let φ (x : State n) := Φ G d N w x.val
  let M₀ := (d : Rat)^2 * totalWeight w
  have hd' : 1 ≤ d := by omega
  have weightpos : 0 ≤ totalWeight w := sumL_nonneg _ (fun _ _ => Rat.natCast_nonneg)
  have nonnegM : 0 ≤ M₀ := by
    have pos := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := d)) (Rat.natCast_nonneg (a := d))) weightpos
    unfold M₀; grind only
  have empty (x : State n) (h : live x = []) : φ x ≤ 0 := by
    have zero (i) : x.val i = 0 := by
      have ne : i ∉ support x.val := by change i ∉ live x; rw [h]; simp
      simp only [mem_support] at ne; have := (x.property.1 i).1; grind
    change Φ G d N w x.val ≤ 0; rw [Φ_zero G d N w zero]; exact Rat.le_refl
  have cubeOne : InCube (n := n) (fun _ => 1) := fun _ => ⟨(by decide +kernel : (0 : Rat) ≤ 1), Rat.le_refl⟩
  let start := state (n := n) (fun _ => 1) cubeOne
  apply Exists.elim (Deletion.deletion_induction G w live φ (upper G d N w) M₀ 1 nonnegM
      (by decide +kernel) (fun x => Φ_bounded G hN hd' w _ x.property.1) empty ?_ start)
  · rintro I ⟨hn,hi,_,hφ⟩
    refine ⟨I, hn, hi, Rat.le_trans ?_ hφ⟩
    let C := g N d+((d : Rat)*(d-1)*Moment.root d)*D N d 1
    have H := sumL_le (List.finRange n) (fun i _ =>
      Rat.mul_le_mul_of_nonneg_left (root_ones G d N hd reg hN i) (Rat.natCast_nonneg (a := w i)))
    have eqn : C*totalWeight w = vsum (fun i => (w i : Rat)*C) := by
      unfold totalWeight vsum; rw [← sumL_mul]; apply sumL_congr; intro i _; exact Rat.mul_comm _ _
    change vsum (fun i => (w i : Rat)*C) ≤ Φ G d N w (fun _ => 1) at H
    exact Rat.le_trans (eqn ▸ H) (Φ_normalized G hN hd' w _ cubeOne)
  · intro x t hbad nonempty
    let a := x.val
    let φ₀ := Φ G d N w a
    have cube : InCube a := x.property.1
    by_cases good : ∃ z ∈ support a, (t : Rat) < (w z : Rat) + Φ G d N w (eraseClosed G a z)
    · obtain ⟨z,hz,hpay⟩ := good
      let del := eraseClosed G a z
      have hdel := erased_cube G a cube z
      let y := state del hdel
      have hs : live y = support del := (normalized_spec del hdel).2.2.1
      obtain ⟨hlen,hsub⟩ := support_after G a z hz
      have norm := Φ_normalized G hN hd' w del hdel
      refine Or.inl ⟨z,y,hz,hs ▸ hlen,hs ▸ hsub,?_⟩
      change (t : Rat) < (w z : Rat) + Φ G d N w (normalized del)
      change (t : Rat) < (w z : Rat) + Φ G d N w del at hpay
      grind only
    · apply Or.inr
      intro e he _
      let moved := move G d a e
      have hm := move_cube G d reg cube (Rat.le_of_lt he)
      let y := state moved hm
      have hs₁ : live y = support moved := (normalized_spec moved hm).2.2.1
      have hs₂ : support moved = support a := by
        unfold support; congr 1; funext i
        have z := move_zero_iff G d cube (Rat.le_of_lt he) i
        have hb := (hm i).1
        have ha := (cube i).1
        change 0 ≤ moved i at hb
        change moved i = 0 ↔ a i = 0 at z
        have iff : 0 < moved i ↔ 0 < a i := by grind
        simp only [iff]
      refine ⟨y, hs₁.trans hs₂, ?_⟩
      let center z := (w z : Rat) + Φ G d N w (eraseClosed G a z) - φ₀
      have cmp := sumL_le (List.finRange n) (f := fun z => a z*center z)
        (g := fun z => ((t : Rat)-φ₀)*a z) (fun z _ => by
          by_cases liveZ : 0 < a z
          · have fail := fun hp => good ⟨z,(mem_support _ _).mpr liveZ,hp⟩
            have le : center z ≤ (t : Rat)-φ₀ := by unfold center; grind only
            simpa only [Rat.mul_comm (a z)] using Rat.mul_le_mul_of_nonneg_left le (cube z).1
          · have ha := (cube z).1; have zero : a z = 0 := by grind
            rw [zero, Rat.zero_mul, Rat.mul_zero]; exact Rat.le_refl)
      change vsum (fun z => a z*center z) ≤ sumL _ _ at cmp
      rw [sumL_mul] at cmp
      change vsum _ ≤ ((t : Rat)-φ₀)*vsum a at cmp
      have mass : 1 ≤ vsum a := total_mass x nonempty
      change (t : Rat) < φ₀ at hbad
      have sign : 0 ≤ φ₀-(t : Rat) := by grind
      have scaled := Rat.mul_le_mul_of_nonneg_left mass sign
      have p := weighted_payment G hN hd' reg ht w cube
      change 0 ≤ Φdrift G d N w a+vsum (fun z => a z*center z) at p
      have drift : φ₀-(t : Rat) ≤ Φdrift G d N w a := by grind only
      have gain := Rat.mul_le_mul_of_nonneg_left drift (Rat.le_of_lt he)
      have advance := Φ_move G hN hd' reg w cube (Rat.le_of_lt he)
      have norm := Φ_normalized G hN hd' w moved hm
      change φ₀+e*Φdrift G d N w a ≤ Φ G d N w moved+e*e*M₀ at advance
      change φ₀+e*(φ₀-t) ≤ Φ G d N w (normalized moved)+e*e*M₀
      grind only

end FractionalChromatic
