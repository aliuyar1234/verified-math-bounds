import FugledeCyclic.Weighted
import FugledeCyclic.Dilation

namespace FugledeCyclic
open Finset
variable {N M r : ℕ} [NeZero N] [NeZero M] {A D : Finset (ZMod N)}

def up (N r : ℕ) (x : ZMod M) : ZMod N := (↑(r*x.val) : ZMod N)
def down (M r : ℕ) (b x : ZMod N) : ZMod M := ((x-b).val / r : ℕ)
def lower (M r : ℕ) (b : ZMod N) (A : Finset (ZMod N)) : Finset (ZMod M) :=
  (fiber A r b).image (down M r b)

omit [NeZero N] [NeZero M] in
theorem up_cast (he : N = r*M) (x : ℕ) : up N r (x : ZMod M) = (↑(r*x) : ZMod N) := by
  rw [up,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff,he]
  exact Nat.ModEq.mul_left' _ (by simp [Nat.ModEq])

omit [NeZero N] in
theorem up_add (he : N = r*M) (x y : ZMod M) :
    up N r (x+y) = up N r x + up N r y := by
  rw [show x+y = (↑(x.val+y.val) : ZMod M) by simp, up_cast he, mul_add,Nat.cast_add]
  rfl

theorem up_injective (he : N = r*M) : Function.Injective (up (M := M) N r) := by
  have hr := left_ne_zero_of_mul (he ▸ NeZero.ne N : r*M ≠ 0)
  intro x y h
  rw [up,up,ZMod.natCast_eq_natCast_iff,he,Nat.ModEq.mul_left_cancel_iff' hr,
    ← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at h
  exact h

omit [NeZero M] in
theorem up_red (he : N = r*M) (x : ZMod N) : up N r (red M x) = r • x := by
  rw [red,up_cast he,Nat.cast_mul,ZMod.natCast_zmod_val,nsmul_eq_mul]

omit [NeZero M] in
theorem red_up (he : N = r*M) (x : ZMod M) : red r (up N r x) = 0 := by
  have : NeZero r := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne N : r*M ≠ 0)⟩
  rw [up,red_cast (show r ∣ N from ⟨M,he⟩),Nat.cast_mul,ZMod.natCast_self,zero_mul]

omit [NeZero M] in
theorem up_down (he : N = r*M) {b x : ZMod N} (h : red r x = red r b) :
    up N r (down M r b x) = x-b := by
  have hd : r ∣ N := ⟨M,he⟩
  have hh : r ∣ (x-b).val := by
    rw [← ZMod.natCast_eq_zero_iff,← red,red_sub hd, h,sub_self]
  rw [down,up_cast he,Nat.mul_div_cancel' hh,ZMod.natCast_zmod_val]

omit [NeZero M] in
theorem down_inj (he : N = r*M) (b : ZMod N) :
    Set.InjOn (down M r b) ↑(fiber A r b) := by
  intro x hx y hy hxy
  have h := congrArg (up N r) hxy
  rw [up_down he (mem_filter.mp hx).2,up_down he (mem_filter.mp hy).2] at h
  exact sub_left_injective h

theorem char_up (he : N = r*M) (x : ZMod M) (y : ZMod N) :
    charPair N (up N r x) y = charPair M x (red M y) := by
  have h : red M (x.val : ZMod N) = x := by
    rw [red_cast (show M ∣ N by rw [he]; exact dvd_mul_left ..),ZMod.natCast_zmod_val]
  have hh := charPair_red he y (x.val : ZMod N)
  rw [h, charPair_comm (red M y),← up_red he, h] at hh
  exact (charPair_comm ..).trans hh

theorem fiber_sum (he : N = r*M) (b y : ZMod N) :
    ∑ a ∈ fiber A r b, charPair N a y =
    charPair N b y * ∑ a ∈ lower M r b A, charPair M a (red M y) := by
  rw [lower,sum_image (down_inj he b),mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← char_up he,up_down he (mem_filter.mp ha).2]
  simp only [charPair_std, ← AddChar.map_add_eq_mul,← add_mul,add_sub_cancel]

theorem lower_tiles (he : N = r*M) (f : ZMod N → ZMod M) (hA : A.Nonempty)
    (h : Function.Bijective (fun z : A × D => up N r (f z.1.val) + z.2.val)) (b : ZMod N) :
    TilesWith M (A.image f) (lower M r b D) := by
  have hr : r ∣ N := ⟨M,he⟩
  have hs (g : ZMod M) : ∃ a ∈ A, ∃ d ∈ fiber D r b, f a + down M r b d = g := by
    obtain ⟨⟨⟨a,ha⟩,⟨d,hd⟩⟩,hh⟩ := h.2 (up N r g + b)
    change up N r (f a) + d = up N r g + b at hh
    have hc := congrArg (ZMod.castHom hr (ZMod r)) hh
    rw [map_add,map_add,← red_eq hr,← red_eq hr,← red_eq hr,← red_eq hr,
      red_up he,red_up he,zero_add,zero_add] at hc
    refine ⟨a,ha,d,mem_filter.mpr ⟨hd,hc⟩,up_injective he ?_⟩
    rw [up_add he,up_down he hc,← add_sub_assoc,hh,add_sub_cancel_right]
  obtain ⟨_,_,d,hd,_⟩ := hs 0
  refine ⟨hA.image _,⟨_,mem_image_of_mem (down M r b) hd⟩,fun g => ?_⟩
  obtain ⟨a,ha,d,hd,had⟩ := hs g
  refine ⟨(f a, down M r b d),⟨mem_image_of_mem _ ha,mem_image_of_mem _ hd,had⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
  obtain ⟨e,he',rfl⟩ := mem_image.mp hy
  have hu := congrArg (up N r) (show f c + down M r b e = f a + down M r b d from hxy.trans had.symm)
  rw [up_add he,up_add he,up_down he (mem_filter.mp he').2,
      up_down he (mem_filter.mp hd).2, ← add_sub_assoc,← add_sub_assoc] at hu
  have hpair := h.1 (a₁ := (⟨c,hc⟩,⟨e,(mem_filter.mp he').1⟩))
    (a₂ := (⟨a,ha⟩,⟨d,(mem_filter.mp hd).1⟩)) (sub_left_injective hu)
  exact congrArg (fun z : A × D => (f z.1.val,down M r b z.2.val)) hpair

end FugledeCyclic
