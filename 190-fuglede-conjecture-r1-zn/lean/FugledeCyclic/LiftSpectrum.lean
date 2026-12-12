import FugledeCyclic.CoreSpectrum

namespace FugledeCyclic
open Finset
variable {N M r : ℕ} [NeZero N] [NeZero M] {A D : Finset (ZMod N)}

theorem spectral_lift (he : N = r*M) (hi : Set.InjOn (red (N := N) M) ↑A)
    (h : IsSpectral M (A.image (red M))) : IsSpectral N A := by
  obtain ⟨L,hL⟩ := h
  have ha : A.Nonempty := by
    obtain ⟨_,hx⟩ := hL.1
    obtain ⟨x,hx,_⟩ := mem_image.mp hx
    exact ⟨x,hx⟩
  apply spectral_of_family ha (fun i : L => up N r i.val) _
    ((up_injective he).comp Subtype.val_injective)
  · intro i j hne
    have hh := hL.2.2 i.val i.property j.val j.property (fun e => hne (Subtype.ext e))
    rw [sum_image hi] at hh
    have hs : up N r i.val - up N r j.val = up N r (i.val-j.val) := by
      rw [sub_eq_iff_eq_add,← up_add he,sub_add_cancel]
    rw [hs]
    simp_rw [fun x => charPair_comm x (up N r (i.val-j.val)),char_up he,
      fun x => charPair_comm (i.val-j.val) (red M x)]
    exact hh
  · rw [Fintype.card_coe,← hL.2.1,card_image_of_injOn hi]

theorem sum_from_fibers (he : N = r*M) {L : Finset (ZMod M)}
    (hs : ∀ b, IsSpectralPair M (lower M r b A) L)
    {x y : ZMod N} (hx : red M x ∈ L) (hy : red M y ∈ L) (hne : x ≠ y) :
    ∑ a ∈ A, charPair N a (x-y) = 0 := by
  have hd : M ∣ N := by rw [he]; exact dvd_mul_left ..
  by_cases h : red M x = red M y
  · have : NeZero r := ⟨left_ne_zero_of_mul (he ▸ NeZero.ne N : r*M ≠ 0)⟩
    have he' := he.trans (mul_comm ..)
    have hzero : red M (x-y) = 0 := by rw [red_sub hd,h,sub_self]
    let w := down r M 0 (x-y)
    have hw : up N M w = x-y := by
      have hh := up_down he' (b := 0) (x := x-y) (by simp [hzero,show red M (0 : ZMod N) = 0 by simp [red]])
      simpa only [sub_zero] using hh
    have hne' : w ≠ 0 := by
      intro hw'
      rw [hw'] at hw
      exact sub_ne_zero.mpr hne (by simpa [up] using hw.symm)
    have hh (b : ZMod r) :
        ∑ a ∈ A with red r a = b, charPair N a (x-y) = charPair r b w * L.card := by
      have hf := fiber_sum (A := A) he (b.val : ZMod N) (x-y)
      rw [hzero] at hf
      have ht : charPair N (b.val : ZMod N) (x-y) = charPair r b w := by
        rw [← hw,charPair_comm,char_up he',red_cast (show r ∣ N from ⟨_,he⟩),
          ZMod.natCast_zmod_val,charPair_comm]
      rw [ht] at hf
      simpa only [fiber,red_cast (show r ∣ N from ⟨_,he⟩),ZMod.natCast_zmod_val,
        charPair_zero,sum_const,nsmul_eq_mul,mul_one,(hs (b.val : ZMod N)).2.1] using hf
    rw [← sum_fiberwise A (red r)]
    simp only [hh,← sum_mul,charPair_sum _ hne',zero_mul]
  · apply fibers_vanish he
    intro b
    rw [red_sub hd]
    exact (hs b).2.2 _ hx _ hy h

theorem spectral_from_core (he : N = r*M) (h : TilesWith N A D) (hc : r.Coprime D.card)
    (hu : CommonSpectrum (D.image (red M))) : IsSpectral N A := by
  obtain ⟨L,hL⟩ := hu
  obtain ⟨hi,hf⟩ := h.symm.shrink he hc
  have hs (b : ZMod N) := hL _ (hf b).symm
  let f : L × Fin r → ZMod N := fun z => ↑(z.1.val.val + M*z.2.val)
  have hr (z : L × Fin r) : red M (f z) = z.1.val := by
    rw [show f z = _ from rfl,red_cast (show M ∣ N by rw [he]; exact dvd_mul_left ..)]
    simp
  have hj : Function.Injective f := by
    intro x y heq
    have hl := (hr x).symm.trans ((congrArg (red M) heq).trans (hr y))
    have ht (z : L × Fin r) : (f z).val = z.1.val.val + M*z.2.val := by
      unfold f
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
      have hlt := Nat.mul_le_mul_left M z.2.isLt
      rw [Nat.mul_succ] at hlt
      have := z.1.val.val_lt
      rw [he,mul_comm r M]
      omega
    have hxy := (ht x).symm.trans ((congrArg ZMod.val heq).trans (ht y))
    rw [hl] at hxy
    exact Prod.ext (Subtype.ext hl) (Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos _)
      (Nat.add_left_cancel hxy)))
  apply spectral_of_family h.1 f _ hj
  · intro x y hn
    exact sum_from_fibers he hs (by rw [hr]; exact x.1.property)
      (by rw [hr]; exact y.1.property) (hj.ne hn)
  · have ht := (hf 0).symm.card
    rw [(hs 0).2.1,card_image_of_injOn hi] at ht
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    apply Nat.eq_of_mul_eq_mul_right (card_pos.mpr h.2.1)
    refine (h.card.trans he).trans ?_
    conv_lhs => rhs; rw [← ht]
    ac_rfl

end FugledeCyclic
