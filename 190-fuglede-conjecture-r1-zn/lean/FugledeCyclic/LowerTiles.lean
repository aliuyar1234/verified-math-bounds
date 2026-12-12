import FugledeCyclic.Subgroup

namespace FugledeCyclic
open Finset
variable {N M r : ℕ} [NeZero N] [NeZero M] {A D : Finset (ZMod N)}

def Fixed (r : ℕ) (A : Finset (ZMod N)) := ∃ b : ZMod N, fiber A r b = A

theorem TilesWith.lower_fixed (he : N = r*M) (h : TilesWith N A D) {a : ZMod N}
    (ha : fiber A r a = A) (b : ZMod N) :
    TilesWith M (lower M r a A) (lower M r b D) := by
  rw [lower,ha]
  apply lower_tiles he _ h.1
  have heq : (fun z : A × D => up N r (down M r a z.1.val) + z.2.val) =
      (fun z => sumMap A D z - a) := by
    funext z
    have hz : z.1.val ∈ fiber A r a := ha.symm ▸ z.1.property
    rw [up_down he (mem_filter.mp hz).2,sumMap]
    abel
  rw [heq]
  exact (Equiv.subRight a).bijective.comp h.bijective

theorem TilesWith.shrink (he : N = r*M) (h : TilesWith N A D)
    (hc : r.Coprime A.card) :
    Set.InjOn (red (N := N) M) ↑A ∧
      ∀ b : ZMod N, TilesWith M (A.image (red M)) (lower M r b D) := by
  have hr := Nat.pos_of_mul_pos_right (he ▸ NeZero.pos N : 0 < r*M)
  have hh := dilation (fun d : D => d.val) hr (κ := ↥A) (by simpa using hc)
    (fun a : A => a.val) h.symm.bijective
  have hb : Function.Bijective (fun z : A × D => up N r (red M z.1.val) + z.2.val) := by
    simp only [up_red he,add_comm]
    exact hh.comp (Equiv.prodComm _ _).bijective
  refine ⟨?_,fun b => lower_tiles he (red M) h.1 hb b⟩
  intro x hx y hy heq
  obtain ⟨d,hd⟩ := h.2.1
  have hz := hb.1 (a₁ := (⟨x,hx⟩,⟨d,hd⟩)) (a₂ := (⟨y,hy⟩,⟨d,hd⟩))
    (congrArg (fun z => up N r z + d) heq)
  exact congrArg (fun z : A × D => z.1.val) hz

theorem TilesWith.lower_size (he : N = r*M) (h : TilesWith N A D) {a : ZMod N}
    (ha : fiber A r a = A) (b : ZMod N) :
    A.card * (lower M r b D).card = M := by
  have hh := (h.lower_fixed he ha b).card
  rwa [lower,card_image_of_injOn (down_inj he a),ha] at hh

omit [NeZero N] in
theorem char_ne (a y : ZMod N) : charPair N a y ≠ 0 := Complex.exp_ne_zero _

theorem fixed_vanish (he : N = r*M) {a : ZMod N} (ha : fiber A r a = A) (y : ZMod N) :
    (∑ x ∈ lower M r a A, charPair M x (red M y)) = 0 ↔
    (∑ x ∈ A, charPair N x y) = 0 := by
  have hh := fiber_sum (A := A) he a y
  rw [ha] at hh
  rw [hh,mul_eq_zero,or_iff_right (char_ne a y)]

theorem fibers_vanish (he : N = r*M) {y : ZMod N}
    (hz : ∀ b, ∑ x ∈ lower M r b A, charPair M x (red M y) = 0) :
    ∑ a ∈ A, charPair N a y = 0 := by
  have : NeZero r := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne N : r*M ≠ 0)⟩
  rw [← sum_fiberwise A (red r)]
  refine sum_eq_zero fun b _ => ?_
  have h := fiber_sum (A := A) he (b.val : ZMod N) y
  rw [hz,mul_zero] at h
  simpa only [fiber,red_cast (show r ∣ N from ⟨M,he⟩),ZMod.natCast_zmod_val] using h

end FugledeCyclic
